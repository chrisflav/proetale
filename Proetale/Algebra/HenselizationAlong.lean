/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.LocalProperties.Exactness
import Proetale.Algebra.Etale
import Proetale.Algebra.IndEtale
import Proetale.Algebra.IndWeaklyEtale
import Proetale.Algebra.IndZariski
import Proetale.Algebra.WLocal
import Proetale.Mathlib.RingTheory.Etale.Prod
import Proetale.Mathlib.RingTheory.Henselian

/-!
# Generalized Henselization along a ring homomorphism

Given a class `P` of finitely presented ring homomorphisms that contains identities, is stable
under composition and pushouts (cobase change), has codiagonals in `P`, and pre-ind-spreads
(in particular `P = CommRingCat.etale` or `P = CommRingCat.isLocalIso`), we construct for any
ring homomorphism `R → A` (given as an `Algebra R A` instance) the **generalized `P`-Henselization**
of `R` along `R → A`:
$$
H_P(R \to A) := \varinjlim_{(B,\, B \to_R A),\, R \to B \in P} B.
$$

## Main results

- **Universal property (Sections 1–2)**: `HenselizationAlong P R A` is `Ind-P` over `R`
  (`ind_mem`, `indEtale`, `indZariski`), admits retractions for all `P`-algebras over `A`
  (`exists_retraction_of_mem`), and satisfies the universal bijection
  `(D →ₐ H_P(R → A)) ≃ (D →ₐ A)` for every `Ind-P` algebra `D` (`algHomEquiv_of_ind`,
  `algHomEquiv_of_ind_over`), making `H_P(R → -)` right adjoint to `Ind-P` algebras over `R`.
  In particular, `H_P(R → A) → H_P(S → A)` is bijective whenever `R → S` is `Ind-P`
  (`bijective_map_of_ind`).
- **Product of fields (Section 3)**: for any `P ≥ CommRingCat.isLocalIso` and any product of
  fields `A = ∏_{i : I} K_i`, the Jacobson radical of `H = H_P(R → A)` equals `ker(H → A)`
  (`jacobson_eq_ker_toBase`), idempotents lift uniquely from subsets of `I`
  (`existsUnique_idempotent_of_subset`), `H` is w-local (`isWLocalRing`) with extremally
  disconnected `π₀(Spec H)` (`extremallyDisconnected_connectedComponents`), and every
  localization `Hₘ` at a maximal ideal is a quotient of `H`
  (`surjective_algebraMap_localization_atPrime`).
- **Ind-Zariski cover (Section 4)**: `ZariskizationCover R := H_{isLocalIso}(R → ∏_{p} κ(p))`
  is a faithfully flat, ind-Zariski, w-local cover of `R` with extremally disconnected `π₀`.
- **W-contractible cover (Section 5)**: for `P = CommRingCat.etale` and a product of
  algebraically closed fields, every faithfully flat ind-étale cover splits directly from the
  universal property (`exists_retraction_of_indEtale_faithfullyFlat`), and `H` is w-strictly
  local (`isWStrictlyLocalRing`). Specializing to `A = ∏_{p ∈ Spec R} κ(p)̄` yields the
  w-contractible cover `WContractibleCover R`.
- **Weakly étale factorization / Stacks 097Z (Section 6)**: for any weakly étale `R → S` and any
  product of algebraically closed fields `∏ K_i`, the functorial map
  `H_{etale}(R → ∏ K_i) → H_{etale}(S → ∏ K_i)` is bijective (`bijective_map_of_weaklyEtale`),
  yielding a direct proof of Stacks 097Z (`exists_indEtale_of_weaklyEtale`).
-/

universe u

open CategoryTheory Limits PrimeSpectrum TensorProduct

noncomputable section

/-! ## Morphism property instances for `CommRingCat.etale` and `CommRingCat.isLocalIso` -/

namespace CommRingCat

/-- The morphism property of local isomorphisms in `CommRingCat`. -/
abbrev isLocalIso : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.IsLocalIso

lemma isLocalIso_le_etale : isLocalIso.{u} ≤ etale.{u} := by
  intro X Y f hf
  change f.hom.Etale
  algebraize [f.hom]
  haveI : Algebra.IsLocalIso X Y := hf
  haveI : Algebra.Etale X Y := Algebra.IsLocalIso.etale X Y
  rwa [← f.hom.algebraMap_toAlgebra, RingHom.etale_algebraMap]

instance : isLocalIso.{u}.IsMultiplicative where
  id_mem R := by
    change (RingHom.id R).IsLocalIso
    exact RingHom.IsLocalIso.of_bijective Function.bijective_id
  comp_mem {_ _ _} _ _ hf hg := RingHom.IsLocalIso.comp hg hf

instance : isLocalIso.{u}.IsStableUnderCobaseChange := by
  rw [isLocalIso, RingHom.isStableUnderCobaseChange_toMorphismProperty_iff]
  exact RingHom.IsLocalIso.isStableUnderBaseChange

instance (R : CommRingCat.{u}) :
    EssentiallySmall.{u} (MorphismProperty.Under isLocalIso.{u} ⊤ R) :=
  essentiallySmall_of_le (fun _ _ _ hf ↦
    .of_finitePresentation (isLocalIso_le_etale _ hf).2) _

/-- Any surjective étale ring homomorphism is a localization away from an idempotent, hence a
local isomorphism. -/
lemma isLocalIso_of_etale_of_surjective {X Y : CommRingCat.{u}} (f : X ⟶ Y)
    (hf : etale f) (hsurj : Function.Surjective f.hom) :
    isLocalIso f := by
  change f.hom.IsLocalIso
  algebraize [f.hom]
  haveI : Algebra.Etale X Y := hf
  have hsurj' : Function.Surjective (Algebra.ofId X Y) := hsurj
  obtain ⟨e, he, hfe⟩ :=
    (Ideal.isIdempotentElem_iff_of_fg _
      (Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId X Y) hsurj')).mp
      ((Algebra.FormallyEtale.iff_of_surjective hsurj').mp inferInstance)
  haveI : IsLocalization.Away (1 - e) Y :=
    IsLocalization.away_of_isIdempotentElem he.one_sub (hfe.trans (by simp)) hsurj'
  haveI : Algebra.IsStandardOpenImmersion X Y := ⟨1 - e, inferInstance⟩
  haveI : Algebra.IsLocalIso X Y := inferInstance
  rwa [← f.hom.algebraMap_toAlgebra, RingHom.isLocalIso_algebraMap]

/-- For any étale morphism `f : X ⟶ Y`, the codiagonal `pushout f f ⟶ Y` is étale. -/
lemma etale_codiag {X Y : CommRingCat.{u}} (f : X ⟶ Y) (hf : etale f) :
    etale (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y) := by
  set Z : CommRingCat.{u} := pushout f f
  have hinl : etale (pushout.inl f f) := etale.pushout_inl f f hf
  set g : Y ⟶ Z := pushout.inl f f
  set h : Z ⟶ Y := pushout.desc (𝟙 Y) (𝟙 Y) rfl
  have hgh : g ≫ h = 𝟙 Y := pushout.inl_desc _ _ _
  change h.hom.Etale
  algebraize [g.hom, h.hom]
  haveI : Algebra.Etale Y Z := hinl
  have hcomp : h.hom.comp g.hom = RingHom.id Y := congrArg CommRingCat.Hom.hom hgh
  haveI : IsScalarTower Y Z Y :=
    IsScalarTower.of_algebraMap_eq fun y ↦ by
      change y = h.hom (g.hom y)
      exact (RingHom.congr_fun hcomp y).symm
  haveI : Algebra.Etale Y Y := inferInstance
  haveI : Algebra.Etale Z Y := Algebra.Etale.of_restrictScalars Y Z Y
  rwa [← h.hom.algebraMap_toAlgebra, RingHom.etale_algebraMap]

/-- For any local isomorphism `f : X ⟶ Y`, the codiagonal `pushout f f ⟶ Y` is a local
isomorphism. -/
lemma isLocalIso_codiag {X Y : CommRingCat.{u}} (f : X ⟶ Y) (hf : isLocalIso f) :
    isLocalIso (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y) := by
  refine isLocalIso_of_etale_of_surjective _ (etale_codiag f (isLocalIso_le_etale f hf)) ?_
  intro y
  refine ⟨(pushout.inl f f).hom y, ?_⟩
  have h := congrArg (fun k : Y ⟶ Y ↦ k.hom y)
    (pushout.inl_desc (𝟙 Y) (𝟙 Y) (rfl : f ≫ 𝟙 Y = f ≫ 𝟙 Y))
  exact h

end CommRingCat

/-! ## Section 1: Generalized `P`-Henselization along a ring homomorphism -/

namespace HenselizationAlong

/-- Hypotheses on a morphism property `P` of `CommRingCat` ensuring that the generalized
`P`-Henselization `H_P(R → A)` is a filtered colimit of `P`-algebras over `R` satisfying the
right lifting property and universal bijection against `Ind-P`. -/
class GoodProperty (P : MorphismProperty CommRingCat.{u}) : Prop extends
    P.IsMultiplicative, P.IsStableUnderCobaseChange, MorphismProperty.PreIndSpreads.{u} P where
  respectsIso : P.RespectsIso := by infer_instance
  codiag_mem : ∀ {X Y : CommRingCat.{u}} (f : X ⟶ Y),
    P f → P (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y)
  essentiallySmall_under : ∀ (R : CommRingCat.{u}),
    EssentiallySmall.{u} (MorphismProperty.Under P ⊤ R)

attribute [instance] GoodProperty.respectsIso GoodProperty.essentiallySmall_under

instance : GoodProperty CommRingCat.etale.{u} where
  codiag_mem := CommRingCat.etale_codiag
  essentiallySmall_under _ := inferInstance

instance : GoodProperty CommRingCat.isLocalIso.{u} where
  codiag_mem := CommRingCat.isLocalIso_codiag
  essentiallySmall_under _ := inferInstance

section Definition

variable (P : MorphismProperty CommRingCat.{u})
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The object property on `CommAlgCat R` of algebras whose structure map lies in `P`. -/
def objProp : ObjectProperty (CommAlgCat.{u} R) :=
  fun B ↦ P (CommRingCat.ofHom (algebraMap R B))

/-- The indexing category of `P`-factorizations `R → B → A` of `R → A`. -/
abbrev Index :=
  CostructuredArrow (objProp P R).ι (CommAlgCat.of R A)

/-- Construct an object of `Index P R A` from a `P`-algebra `B` over `R` equipped with an
`R`-algebra homomorphism `B →ₐ[R] A`. -/
def indexMk {B : Type u} [CommRing B] [Algebra R B]
    (hB : P (CommRingCat.ofHom (algebraMap R B))) (h : B →ₐ[R] A) :
    Index P R A :=
  CostructuredArrow.mk (S := (objProp P R).ι)
    (Y := ⟨CommAlgCat.of R B, hB⟩) (CommAlgCat.ofHom h)

variable [GoodProperty P]

instance essentiallySmall_objProp : EssentiallySmall.{u} (objProp P R).FullSubcategory := by
  haveI : EssentiallySmall.{u} (MorphismProperty.Under P ⊤ (CommRingCat.of R)) :=
    GoodProperty.essentiallySmall_under (P := P) (CommRingCat.of R)
  let F : (objProp P R).FullSubcategory ⥤ MorphismProperty.Under P ⊤ (CommRingCat.of R) :=
    { obj := fun X ↦
        MorphismProperty.Under.mk (P := P) (Q := ⊤)
          (CommRingCat.ofHom (algebraMap R X.obj)) X.property
      map := fun {X Y} f ↦
        MorphismProperty.Under.homMk (CommRingCat.ofHom f.hom.hom.toRingHom)
          (by ext r; exact f.hom.hom.commutes r) trivial
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let hff : F.FullyFaithful :=
    { preimage := fun {X Y} f ↦
        ObjectProperty.homMk (CommAlgCat.ofHom
          { toRingHom := f.right.hom
            commutes' := fun r ↦
              (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (MorphismProperty.Under.w f)) r) })
      map_preimage := fun _ ↦ rfl
      preimage_map := fun _ ↦ rfl }
  haveI : F.Full := hff.full
  haveI : F.Faithful := hff.faithful
  exact essentiallySmall_of_fully_faithful.{u} F

instance essentiallySmall_index : EssentiallySmall.{u} (Index P R A) := by
  dsimp only [Index]
  haveI : ∀ (X : (objProp P R).FullSubcategory),
      Small.{u} ((objProp P R).ι.obj X ⟶ CommAlgCat.of R A) := fun _ ↦ inferInstance
  infer_instance

/-- The indexing category `Index P R A` is filtered: it has an initial object (`R`), binary
coproducts (`B₁ ⊗_R B₂`), and coequalizers (pushout of the codiagonal `B₁ ⊗_R B₁ → B₁`). -/
instance isFiltered_index : IsFiltered (Index P R A) where
  nonempty :=
    ⟨indexMk P R A (P.id_mem (CommRingCat.of R)) (Algebra.ofId R A)⟩
  cocone_objs X Y := by
    let B₁ : Type u := X.left.obj
    let B₂ : Type u := Y.left.obj
    have hP₂ : P (CommRingCat.ofHom (algebraMap B₁ (B₁ ⊗[R] B₂))) := by
      letI : Algebra B₂ (B₁ ⊗[R] B₂) := Algebra.TensorProduct.rightAlgebra
      have hpo : IsPushout (CommRingCat.ofHom (algebraMap R B₁))
          (CommRingCat.ofHom (algebraMap R B₂))
          (CommRingCat.ofHom (algebraMap B₁ (B₁ ⊗[R] B₂)))
          (CommRingCat.ofHom (algebraMap B₂ (B₁ ⊗[R] B₂))) := by
        rw [CommRingCat.isPushout_iff_isPushout]
        exact Algebra.IsPushout.of_equiv (AlgEquiv.refl : B₁ ⊗[R] B₂ ≃ₐ[B₁] B₁ ⊗[R] B₂) rfl
      exact P.of_isPushout hpo Y.left.property
    have hP : P (CommRingCat.ofHom (algebraMap R (B₁ ⊗[R] B₂))) := by
      have hcomp : CommRingCat.ofHom (algebraMap R (B₁ ⊗[R] B₂)) =
          CommRingCat.ofHom (algebraMap R B₁) ≫
            CommRingCat.ofHom (algebraMap B₁ (B₁ ⊗[R] B₂)) := by
        ext r; exact IsScalarTower.algebraMap_apply R B₁ (B₁ ⊗[R] B₂) r
      rw [hcomp]
      exact P.comp_mem _ _ X.left.property hP₂
    let hXY : B₁ ⊗[R] B₂ →ₐ[R] A :=
      Algebra.TensorProduct.lift X.hom.hom Y.hom.hom fun _ _ ↦ Commute.all _ _
    let Z : Index P R A := indexMk P R A hP hXY
    refine ⟨Z, ?_, ?_, trivial⟩
    · refine CostructuredArrow.homMk
        (ObjectProperty.homMk (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B₁) (B := B₂)))) ?_
      apply CommAlgCat.hom_ext; ext b₁
      simp [hXY, Z, indexMk]
    · refine CostructuredArrow.homMk
        (ObjectProperty.homMk (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := B₁) (B := B₂)))) ?_
      apply CommAlgCat.hom_ext; ext b₂
      simp [hXY, Z, indexMk]
  cocone_maps {X Y} φ₁ φ₂ := by
    let gX : CommRingCat.of R ⟶ CommRingCat.of X.left.obj :=
      CommRingCat.ofHom (algebraMap R X.left.obj)
    let gY : CommRingCat.of R ⟶ CommRingCat.of Y.left.obj :=
      CommRingCat.ofHom (algebraMap R Y.left.obj)
    let f₁ : CommRingCat.of X.left.obj ⟶ CommRingCat.of Y.left.obj :=
      CommRingCat.ofHom φ₁.left.hom.hom.toRingHom
    let f₂ : CommRingCat.of X.left.obj ⟶ CommRingCat.of Y.left.obj :=
      CommRingCat.ofHom φ₂.left.hom.hom.toRingHom
    have hf₁w : gX ≫ f₁ = gY := by ext r; exact φ₁.left.hom.hom.commutes r
    have hf₂w : gX ≫ f₂ = gY := by ext r; exact φ₂.left.hom.hom.commutes r
    -- Codiagonal `Δ : X ⊗_R X → X` lies in `P`, pushed out along `(f₁, f₂)` to coequalize `f₁, f₂`.
    let Δ : pushout gX gX ⟶ CommRingCat.of X.left.obj := pushout.desc (𝟙 _) (𝟙 _) rfl
    have hΔ : P Δ := GoodProperty.codiag_mem gX X.left.property
    let f₁₂ : pushout gX gX ⟶ CommRingCat.of Y.left.obj :=
      pushout.desc f₁ f₂ (hf₁w.trans hf₂w.symm)
    let Q : CommRingCat.{u} := pushout Δ f₁₂
    let q : CommRingCat.of Y.left.obj ⟶ Q := pushout.inr Δ f₁₂
    have hq : P q := P.pushout_inr Δ f₁₂ hΔ
    have hqeq : f₁ ≫ q = f₂ ≫ q := by
      have h1 : pushout.inl gX gX ≫ f₁₂ ≫ q = f₁ ≫ q := by rw [pushout.inl_desc_assoc]
      have h2 : pushout.inr gX gX ≫ f₁₂ ≫ q = f₂ ≫ q := by rw [pushout.inr_desc_assoc]
      rw [← h1, ← h2, pushout.condition.symm, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
    let hX : CommRingCat.of X.left.obj ⟶ CommRingCat.of A :=
      CommRingCat.ofHom X.hom.hom.toRingHom
    let hY : CommRingCat.of Y.left.obj ⟶ CommRingCat.of A :=
      CommRingCat.ofHom Y.hom.hom.toRingHom
    have hf₁A : f₁ ≫ hY = hX := by
      ext x; exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom φ₁.w) x
    have hf₂A : f₂ ≫ hY = hX := by
      ext x; exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom φ₂.w) x
    have hΔA : Δ ≫ hX = f₁₂ ≫ hY := by
      apply pushout.hom_ext
      · rw [pushout.inl_desc_assoc, Category.id_comp, pushout.inl_desc_assoc, hf₁A]
      · rw [pushout.inr_desc_assoc, Category.id_comp, pushout.inr_desc_assoc, hf₂A]
    let hQ : Q ⟶ CommRingCat.of A := pushout.desc hX hY hΔA
    letI : Algebra R Q := (gY ≫ q).hom.toAlgebra
    have hPQ : P (CommRingCat.ofHom (algebraMap R Q)) :=
      P.comp_mem _ _ Y.left.property hq
    let hQalg : Q →ₐ[R] A :=
      { toRingHom := hQ.hom
        commutes' := fun r ↦ by
          change ((gY ≫ q) ≫ hQ).hom r = algebraMap R A r
          rw [Category.assoc, show q ≫ hQ = hY from pushout.inr_desc _ _ _]
          exact Y.hom.hom.commutes r }
    let Z : Index P R A := indexMk P R A hPQ hQalg
    let qAlg : Y.left.obj →ₐ[R] Q :=
      { toRingHom := q.hom, commutes' := fun _ ↦ rfl }
    refine ⟨Z, CostructuredArrow.homMk (ObjectProperty.homMk (CommAlgCat.ofHom qAlg)) ?_, ?_⟩
    · apply CommAlgCat.hom_ext; ext y
      change (q ≫ hQ).hom y = Y.hom.hom y
      rw [pushout.inr_desc]; rfl
    · apply CostructuredArrow.hom_ext
      apply InducedCategory.hom_ext
      apply CommAlgCat.hom_ext; ext x
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hqeq) x

/-- The small filtered diagram of `P`-algebras over `R` mapping to `A`. -/
def diagram : SmallModel.{u} (Index P R A) ⥤ CommAlgCat.{u} R :=
  (equivSmallModel.{u} (Index P R A)).inverse ⋙
    CostructuredArrow.proj (objProp P R).ι (CommAlgCat.of R A) ⋙
    (objProp P R).ι

instance isFiltered_smallModel_index : IsFiltered (SmallModel.{u} (Index P R A)) :=
  IsFiltered.of_equivalence (equivSmallModel.{u} (Index P R A))

/-- The **generalized `P`-Henselization** of `R` along `R → A`, defined as the filtered colimit
of all `P`-algebras over `R` equipped with an `R`-algebra map to `A`. -/
def _root_.HenselizationAlong (P : MorphismProperty CommRingCat.{u})
    [GoodProperty P] (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : Type u :=
  (colimit (diagram P R A) : CommAlgCat.{u} R)

instance : CommRing (HenselizationAlong P R A) :=
  inferInstanceAs (CommRing (colimit (diagram P R A) : CommAlgCat.{u} R))

instance : Algebra R (HenselizationAlong P R A) :=
  inferInstanceAs (Algebra R (colimit (diagram P R A) : CommAlgCat.{u} R))

/-- The `CommAlgCat R` object underlying `HenselizationAlong P R A`. -/
abbrev obj : CommAlgCat.{u} R :=
  CommAlgCat.of R (HenselizationAlong P R A)

/-- The canonical `R`-algebra map from an index `i : Index P R A` into
`HenselizationAlong P R A`. -/
def ι (i : Index P R A) : i.left.obj ⟶ obj P R A :=
  ((objProp P R).ι.map (((equivSmallModel.{u} (Index P R A)).unitIso.app i).hom.left)) ≫
    colimit.ι (diagram P R A) ((equivSmallModel.{u} (Index P R A)).functor.obj i)

lemma ι_w {i j : Index P R A} (f : i ⟶ j) :
    (objProp P R).ι.map f.left ≫ ι P R A j = ι P R A i := by
  dsimp only [ι]
  have hnatL : f.left ≫ ((equivSmallModel.{u} (Index P R A)).unitIso.app j).hom.left =
      ((equivSmallModel.{u} (Index P R A)).unitIso.app i).hom.left ≫
        ((equivSmallModel.{u} (Index P R A)).inverse.map
          ((equivSmallModel.{u} (Index P R A)).functor.map f)).left :=
    congrArg CommaMorphism.left ((equivSmallModel.{u} (Index P R A)).unitIso.hom.naturality f)
  rw [← Category.assoc, ← Functor.map_comp, hnatL, Functor.map_comp, Category.assoc]
  exact whisker_eq _ (colimit.w (diagram P R A)
    ((equivSmallModel.{u} (Index P R A)).functor.map f))

/-- The canonical `R`-algebra map `B →ₐ[R] HenselizationAlong P R A` for any `P`-algebra `B`
over `R` equipped with `h : B →ₐ[R] A`. -/
def ofObj {B : Type u} [CommRing B] [Algebra R B]
    (hB : P (CommRingCat.ofHom (algebraMap R B))) (h : B →ₐ[R] A) :
    B →ₐ[R] HenselizationAlong P R A :=
  (ι P R A (indexMk P R A hB h)).hom

/-- The cocone of `diagram P R A` with cone point `A`. -/
def toBaseCocone : Cocone (diagram P R A) where
  pt := CommAlgCat.of R A
  ι :=
    { app := fun j ↦ ((equivSmallModel.{u} (Index P R A)).inverse.obj j).hom
      naturality := fun _ _ f ↦ by
        simpa using ((equivSmallModel.{u} (Index P R A)).inverse.map f).w }

/-- The canonical `R`-algebra map `toBase : HenselizationAlong P R A →ₐ[R] A`. -/
def toBase : HenselizationAlong P R A →ₐ[R] A :=
  (colimit.desc (diagram P R A) (toBaseCocone P R A)).hom

@[simp]
lemma toBase_colimit_ι (j : SmallModel.{u} (Index P R A)) :
    colimit.ι (diagram P R A) j ≫ CommAlgCat.ofHom (toBase P R A) =
      ((equivSmallModel.{u} (Index P R A)).inverse.obj j).hom :=
  colimit.ι_desc (toBaseCocone P R A) j

@[simp]
lemma toBase_ι (i : Index P R A) :
    ι P R A i ≫ CommAlgCat.ofHom (toBase P R A) = i.hom := by
  dsimp only [ι]
  rw [Category.assoc, toBase_colimit_ι]
  exact ((equivSmallModel.{u} (Index P R A)).unitIso.app i).hom.w

@[simp]
lemma toBase_ofObj {B : Type u} [CommRing B] [Algebra R B]
    (hB : P (CommRingCat.ofHom (algebraMap R B))) (h : B →ₐ[R] A) (b : B) :
    toBase P R A (ofObj P R A hB h b) = h b :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (toBase_ι P R A (indexMk P R A hB h))) b

@[simp]
lemma toBase_comp_ofObj {B : Type u} [CommRing B] [Algebra R B]
    (hB : P (CommRingCat.ofHom (algebraMap R B))) (h : B →ₐ[R] A) :
    (toBase P R A).comp (ofObj P R A hB h) = h :=
  AlgHom.ext (toBase_ofObj P R A hB h)

/-- `HenselizationAlong P R A` is `Ind-P` over `R`. -/
theorem ind_mem :
    MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R (HenselizationAlong P R A))) := by
  let J := SmallModel.{u} (Index P R A)
  let D : J ⥤ CommRingCat.{u} := diagram P R A ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  let c : Cocone D := (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).mapCocone
    (colimit.cocone (diagram P R A))
  have hc : IsColimit c :=
    isColimitOfPreserves (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
      (colimit.isColimit (diagram P R A))
  refine ⟨J, inferInstance, inferInstance, D,
    { app := fun j ↦ CommRingCat.ofHom (algebraMap R ((diagram P R A).obj j))
      naturality := fun _ _ f ↦ by
        ext r; exact (((diagram P R A).map f).hom.commutes r).symm },
    c.ι, hc, fun j ↦ ⟨((equivSmallModel.{u} (Index P R A)).inverse.obj j).left.property, ?_⟩⟩
  ext r
  exact (colimit.ι (diagram P R A) j).hom.commutes r

/-- When `P = CommRingCat.etale`, `HenselizationAlong` is ind-étale over `R`. -/
instance indEtale : Algebra.IndEtale R (HenselizationAlong CommRingCat.etale.{u} R A) := by
  rw [← RingHom.IndEtale.algebraMap_iff, RingHom.IndEtale.iff_ind_etale]
  exact ind_mem CommRingCat.etale.{u} R A

/-- When `P = CommRingCat.isLocalIso`, `HenselizationAlong` is ind-Zariski over `R`. -/
instance indZariski :
    Algebra.IndZariski R (HenselizationAlong CommRingCat.isLocalIso.{u} R A) := by
  rw [← RingHom.IndZariski.algebraMap_iff, RingHom.IndZariski.iff_ind_isLocalIso]
  exact ind_mem CommRingCat.isLocalIso.{u} R A

/-! ## Section 2: Right lifting property, uniqueness, universal bijection, and functoriality -/

/-- **Right lifting property against `P`**: every `P`-morphism `u : H_P(R → A) → C` equipped with
a factorization `v : C → A` of `toBase` admits a retraction `s : C → H_P(R → A)` over `A`. -/
theorem exists_retraction_of_mem {C : Type u} [CommRing C]
    (u : HenselizationAlong P R A →+* C) (hu : P (CommRingCat.ofHom u))
    (v : C →+* A) (hv : v.comp u = (toBase P R A).toRingHom) :
    ∃ s : C →+* HenselizationAlong P R A,
      s.comp u = RingHom.id _ ∧ (toBase P R A).toRingHom.comp s = v := by
  let J := SmallModel.{u} (Index P R A)
  let D : J ⥤ CommRingCat.{u} := diagram P R A ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  let c : Cocone D := (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).mapCocone
    (colimit.cocone (diagram P R A))
  have hc : IsColimit c :=
    isColimitOfPreserves (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
      (colimit.isColimit (diagram P R A))
  -- Spread `u : H → C` out to a `P`-morphism `f₀ : B_j → C₀` at some stage `j : J`.
  obtain ⟨j, C₀, f₀, w₀, hpo, hf₀⟩ :=
    P.exists_isPushout_of_isFiltered hc (CommRingCat.ofHom u) hu
  let x : Index P R A := (equivSmallModel.{u} (Index P R A)).inverse.obj j
  -- Equip `C₀` with the `R`-algebra structure `R → B_j → C₀` and map `C₀ → C → A`.
  let gB : CommRingCat.of R ⟶ D.obj j := CommRingCat.ofHom (algebraMap R x.left.obj)
  letI : Algebra R C₀ := (gB ≫ f₀).hom.toAlgebra
  have hgC₀ : P (CommRingCat.ofHom (algebraMap R C₀)) := P.comp_mem _ _ x.left.property hf₀
  have hcomm_y : ∀ r : R, (w₀ ≫ CommRingCat.ofHom v).hom ((gB ≫ f₀).hom r) =
      algebraMap R A r := by
    intro r
    have h1 : w₀.hom (f₀.hom (gB.hom r)) = u ((c.ι.app j).hom (gB.hom r)) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpo.w.symm) (gB.hom r)
    have h2 : (c.ι.app j).hom (gB.hom r) = algebraMap R (HenselizationAlong P R A) r :=
      (colimit.ι (diagram P R A) j).hom.commutes r
    change v (w₀.hom (f₀.hom (gB.hom r))) = algebraMap R A r
    rw [h1, h2, ← RingHom.comp_apply, hv]
    exact (toBase P R A).commutes r
  let y_alg : C₀ →ₐ[R] A :=
    { toRingHom := (w₀ ≫ CommRingCat.ofHom v).hom, commutes' := hcomm_y }
  let y : Index P R A := indexMk P R A hgC₀ y_alg
  let f₀_alg : x.left.obj →ₐ[R] C₀ :=
    { toRingHom := f₀.hom, commutes' := fun _ ↦ rfl }
  have hfx : CommAlgCat.ofHom f₀_alg ≫ y.hom = x.hom := by
    apply CommAlgCat.hom_ext; ext b
    change v (w₀.hom (f₀.hom b)) = x.hom.hom b
    have h1 : w₀.hom (f₀.hom b) = u ((colimit.ι (diagram P R A) j).hom b) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpo.w.symm) b
    rw [h1, ← RingHom.comp_apply, hv]
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (toBase_colimit_ι P R A j)) b
  let f_idx : x ⟶ y := CostructuredArrow.homMk (ObjectProperty.homMk (CommAlgCat.ofHom f₀_alg)) hfx
  let ιy : C₀ ⟶ CommRingCat.of (HenselizationAlong P R A) :=
    CommRingCat.ofHom (ι P R A y).hom.toRingHom
  have hιy_w : f₀ ≫ ιy = c.ι.app j := by
    have hw := ι_w P R A f_idx
    have hιx : ι P R A x = colimit.ι (diagram P R A) j := by
      dsimp only [ι, x]
      have hcan : (((equivSmallModel.{u} (Index P R A)).unitIso.app
          ((equivSmallModel.{u} (Index P R A)).inverse.obj j)).hom).left =
          ((equivSmallModel.{u} (Index P R A)).inverse.map
            ((equivSmallModel.{u} (Index P R A)).counitIso.inv.app j)).left :=
        congrArg CommaMorphism.left ((equivSmallModel.{u} (Index P R A)).unit_app_inverse j)
      rw [hcan]
      exact colimit.w (diagram P R A) ((equivSmallModel.{u} (Index P R A)).counitIso.inv.app j)
    ext b
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hw.trans hιx)) b
  let sCat : CommRingCat.of C ⟶ CommRingCat.of (HenselizationAlong P R A) :=
    hpo.desc (𝟙 _) ιy (by rw [Category.comp_id]; exact hιy_w.symm)
  refine ⟨sCat.hom, ?_, ?_⟩
  · ext h
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hpo.inl_desc _ _ _)) h
  · apply RingHom.ext fun c_el ↦ ?_
    have htot : sCat ≫ CommRingCat.ofHom (toBase P R A).toRingHom = CommRingCat.ofHom v := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc, Category.id_comp]
        exact CommRingCat.hom_ext hv.symm
      · rw [hpo.inr_desc_assoc]
        ext z
        exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (toBase_ι P R A y)) z
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom htot) c_el

/-- **Uniqueness of lifts over `A`**: if `B → C` is in `P` and `s₁, s₂ : C → H_P(R → A)` are two
ring homomorphisms that agree on `B` and after composing with `toBase : H_P(R → A) → A`, then
`s₁ = s₂`. -/
theorem eq_of_toBase_comp_eq {B C : Type u} [CommRing B] [CommRing C]
    (g : B →+* C) (hg : P (CommRingCat.ofHom g))
    (s₁ s₂ : C →+* HenselizationAlong P R A)
    (hB : s₁.comp g = s₂.comp g)
    (hA : (toBase P R A).toRingHom.comp s₁ = (toBase P R A).toRingHom.comp s₂) :
    s₁ = s₂ := by
  set gC := CommRingCat.ofHom g
  set s₁C := CommRingCat.ofHom s₁
  set s₂C := CommRingCat.ofHom s₂
  have hBC : gC ≫ s₁C = gC ≫ s₂C := CommRingCat.hom_ext hB
  let Δ : pushout gC gC ⟶ CommRingCat.of C := pushout.desc (𝟙 _) (𝟙 _) rfl
  have hΔ : P Δ := GoodProperty.codiag_mem gC hg
  let s₁₂ : pushout gC gC ⟶ CommRingCat.of (HenselizationAlong P R A) :=
    pushout.desc s₁C s₂C hBC
  let q : CommRingCat.of (HenselizationAlong P R A) ⟶ pushout Δ s₁₂ := pushout.inr Δ s₁₂
  have hq : P q := P.pushout_inr Δ s₁₂ hΔ
  have hqeq : s₁C ≫ q = s₂C ≫ q := by
    have h1 : pushout.inl gC gC ≫ s₁₂ ≫ q = s₁C ≫ q := by rw [pushout.inl_desc_assoc]
    have h2 : pushout.inr gC gC ≫ s₁₂ ≫ q = s₂C ≫ q := by rw [pushout.inr_desc_assoc]
    rw [← h1, ← h2, pushout.condition.symm, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
  let πC := CommRingCat.ofHom (toBase P R A).toRingHom
  have hAC : s₁C ≫ πC = s₂C ≫ πC := CommRingCat.hom_ext hA
  have hΔπ : Δ ≫ s₁C ≫ πC = s₁₂ ≫ πC := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, Category.id_comp, pushout.inl_desc_assoc]
    · rw [pushout.inr_desc_assoc, Category.id_comp, pushout.inr_desc_assoc, hAC]
  let vC : pushout Δ s₁₂ ⟶ CommRingCat.of A := pushout.desc (s₁C ≫ πC) πC hΔπ
  have hvC : vC.hom.comp q.hom = (toBase P R A).toRingHom := by
    have h := pushout.inr_desc (s₁C ≫ πC) πC hΔπ
    exact congrArg CommRingCat.Hom.hom h
  obtain ⟨r, hr, -⟩ := exists_retraction_of_mem P R A q.hom hq vC.hom hvC
  ext c
  have hq_c : q.hom (s₁ c) = q.hom (s₂ c) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hqeq) c
  calc s₁ c = r (q.hom (s₁ c)) := (RingHom.congr_fun hr (s₁ c)).symm
    _ = r (q.hom (s₂ c)) := by rw [hq_c]
    _ = s₂ c := RingHom.congr_fun hr (s₂ c)

/-- **Universal bijection for `P`-algebras over `R`**: postcomposition with `toBase` is a
bijection `(B →ₐ[R] H_P(R → A)) ≃ (B →ₐ[R] A)`. -/
def algHomEquiv_of_mem {B : Type u} [CommRing B] [Algebra R B]
    (hB : P (CommRingCat.ofHom (algebraMap R B))) :
    (B →ₐ[R] HenselizationAlong P R A) ≃ (B →ₐ[R] A) where
  toFun s := (toBase P R A).comp s
  invFun h := ofObj P R A hB h
  left_inv s := by
    apply AlgHom.coe_ringHom_injective
    exact eq_of_toBase_comp_eq P R A (algebraMap R B) hB _ _
      (by ext r; simp)
      (by ext b; simp)
  right_inv h := toBase_comp_ofObj P R A hB h

/-- **Universal bijection for `P`-algebras over `H_P(R → A)`**: postcomposition with `toBase`
is a bijection `(C →ₐ[H] H) ≃ (C →ₐ[H] A)` (where `A` is an `H`-algebra via `toBase`). -/
def algHomEquiv_of_mem_over {C : Type u} [CommRing C]
    [Algebra (HenselizationAlong P R A) C]
    (hC : P (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) C))) :
    letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
    (C →ₐ[HenselizationAlong P R A] HenselizationAlong P R A) ≃
      (C →ₐ[HenselizationAlong P R A] A) := by
  letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
  refine Equiv.ofBijective
    (fun s ↦ (Algebra.ofId (HenselizationAlong P R A) A).comp s) ⟨?_, ?_⟩
  · intro s₁ s₂ h
    apply AlgHom.coe_ringHom_injective
    exact eq_of_toBase_comp_eq P R A (algebraMap (HenselizationAlong P R A) C) hC _ _
      (by ext x; simp)
      (by ext c; exact DFunLike.congr_fun (congrArg AlgHom.toRingHom h) c)
  · intro v
    obtain ⟨s, hs1, hs2⟩ := exists_retraction_of_mem P R A
      (algebraMap (HenselizationAlong P R A) C) hC v.toRingHom
      (by ext x; exact v.commutes x)
    refine ⟨{ toRingHom := s, commutes' := fun x ↦ RingHom.congr_fun hs1 x }, ?_⟩
    ext c
    exact RingHom.congr_fun hs2 c

/-- **Universal bijection for `Ind-P` algebras over `R`**: postcomposition with
`toBase : H_P(R → A) → A` is bijective on `R`-algebra homomorphisms from any `Ind-P` algebra `D`. -/
theorem bijective_toBase_comp_of_ind {D : Type u} [CommRing D] [Algebra R D]
    (hD : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R D))) :
    Function.Bijective (fun φ : D →ₐ[R] HenselizationAlong P R A ↦ (toBase P R A).comp φ) := by
  classical
  obtain ⟨J, _, _, F, t, s, hs, hts⟩ := hD
  refine ⟨?_, ?_⟩
  · intro φ₁ φ₂ hφ
    have hstage : ∀ j : J,
        s.app j ≫ CommRingCat.ofHom φ₁.toRingHom =
          s.app j ≫ CommRingCat.ofHom φ₂.toRingHom := by
      intro j
      apply CommRingCat.hom_ext
      exact eq_of_toBase_comp_eq P R A (t.app j).hom (hts j).1
        (φ₁.toRingHom.comp (s.app j).hom) (φ₂.toRingHom.comp (s.app j).hom)
        (by
          ext r
          have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at htsj
          change φ₁ ((s.app j).hom ((t.app j).hom r)) = φ₂ ((s.app j).hom ((t.app j).hom r))
          rw [htsj]
          exact (φ₁.commutes r).trans (φ₂.commutes r).symm)
        (by
          ext x
          exact DFunLike.congr_fun (congrArg AlgHom.toRingHom hφ) ((s.app j).hom x))
    have heq : CommRingCat.ofHom φ₁.toRingHom = CommRingCat.ofHom φ₂.toRingHom :=
      hs.hom_ext hstage
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom heq
  · intro ψ
    have hlift : ∀ j : J, ∃! g : F.obj j ⟶ CommRingCat.of (HenselizationAlong P R A),
        t.app j ≫ g = CommRingCat.ofHom (algebraMap R (HenselizationAlong P R A)) ∧
        g ≫ CommRingCat.ofHom (toBase P R A).toRingHom =
          s.app j ≫ CommRingCat.ofHom ψ.toRingHom := by
      intro j
      letI : Algebra R (F.obj j) := (t.app j).hom.toAlgebra
      have hP : P (CommRingCat.ofHom (algebraMap R (F.obj j))) := (hts j).1
      let ψj : F.obj j →ₐ[R] A :=
        { toRingHom := ψ.toRingHom.comp (s.app j).hom
          commutes' r := by
            have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r
            simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at htsj
            change (s.app j).hom ((t.app j).hom r) = algebraMap R D r at htsj
            change ψ ((s.app j).hom ((t.app j).hom r)) = algebraMap R A r
            rw [htsj]; exact ψ.commutes r }
      refine ⟨CommRingCat.ofHom (ofObj P R A hP ψj).toRingHom, ⟨?_, ?_⟩, ?_⟩
      · ext r; exact (ofObj P R A hP ψj).commutes r
      · ext x; exact toBase_ofObj P R A hP ψj x
      · intro g ⟨hg1, hg2⟩
        apply CommRingCat.hom_ext
        exact eq_of_toBase_comp_eq P R A (t.app j).hom (hts j).1 _ _
          (by
            ext r
            exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg1) r).trans
              ((ofObj P R A hP ψj).commutes r).symm)
          (by
            ext x
            exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg2) x).trans
              (toBase_ofObj P R A hP ψj x).symm)
    let g : ∀ j : J, F.obj j ⟶ CommRingCat.of (HenselizationAlong P R A) :=
      fun j ↦ (hlift j).choose
    have hg1 : ∀ j, t.app j ≫ g j =
        CommRingCat.ofHom (algebraMap R (HenselizationAlong P R A)) :=
      fun j ↦ (hlift j).choose_spec.1.1
    have hg2 : ∀ j, g j ≫ CommRingCat.ofHom (toBase P R A).toRingHom =
        s.app j ≫ CommRingCat.ofHom ψ.toRingHom :=
      fun j ↦ (hlift j).choose_spec.1.2
    have hnat : ∀ {i j : J} (u : i ⟶ j), F.map u ≫ g j = g i := by
      intro i j u
      refine (hlift i).unique ⟨?_, ?_⟩ (hlift i).choose_spec.1
      · have htnat : t.app i ≫ F.map u = t.app j := by simpa using (t.naturality u).symm
        rw [← Category.assoc, htnat, hg1 j]
      · have hsnat : F.map u ≫ s.app j = s.app i := by simp [s.naturality u]
        rw [Category.assoc, hg2 j, ← Category.assoc, hsnat]
    let cDesc : Cocone F :=
      { pt := CommRingCat.of (HenselizationAlong P R A)
        ι := { app := g, naturality := fun _ _ u ↦ by simp [hnat u] } }
    let desc : CommRingCat.of D ⟶ CommRingCat.of (HenselizationAlong P R A) :=
      hs.desc cDesc
    have hdesc_comm : ∀ r : R, desc.hom (algebraMap R D r) =
        algebraMap R (HenselizationAlong P R A) r := by
      intro r
      obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
      have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at htsj
      have hfac :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hs.fac cDesc j)) ((t.app j).hom r)
      have hg1r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hg1 j)) r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hfac hg1r
      change (s.app j).hom ((t.app j).hom r) = algebraMap R D r at htsj
      change desc.hom ((s.app j).hom ((t.app j).hom r)) = (g j).hom ((t.app j).hom r) at hfac
      change (g j).hom ((t.app j).hom r) = algebraMap R (HenselizationAlong P R A) r at hg1r
      rw [← htsj, hfac, hg1r]
    refine ⟨{ toRingHom := desc.hom, commutes' := hdesc_comm }, ?_⟩
    apply AlgHom.coe_ringHom_injective
    have htot : desc ≫ CommRingCat.ofHom (toBase P R A).toRingHom =
        CommRingCat.ofHom ψ.toRingHom := by
      apply hs.hom_ext; intro j
      rw [hs.fac_assoc, hg2 j]
    exact congrArg CommRingCat.Hom.hom htot

/-- **Universal bijection for `Ind-P` algebras over `R`** (right adjoint to `Ind-P ↪ CommAlgCat R`):
for any `Ind-P` algebra `D` over `R`, postcomposition with `toBase : H_P(R → A) → A` is a
bijection `(D →ₐ[R] H_P(R → A)) ≃ (D →ₐ[R] A)`. -/
def algHomEquiv_of_ind {D : Type u} [CommRing D] [Algebra R D]
    (hD : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R D))) :
    (D →ₐ[R] HenselizationAlong P R A) ≃ (D →ₐ[R] A) :=
  Equiv.ofBijective _ (bijective_toBase_comp_of_ind P R A hD)

/-- **Universal bijection for `Ind-P` algebras over `H = H_P(R → A)`** (Prop form). -/
theorem bijective_toBase_comp_of_ind_over {D : Type u} [CommRing D]
    [Algebra (HenselizationAlong P R A) D]
    (hD : MorphismProperty.ind.{u} P
      (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) D))) :
    letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
    Function.Bijective
      (fun φ : D →ₐ[HenselizationAlong P R A] HenselizationAlong P R A ↦
        (Algebra.ofId (HenselizationAlong P R A) A).comp φ) := by
  classical
  letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
  obtain ⟨J, _, _, F, t, s, hs, hts⟩ := hD
  refine ⟨?_, ?_⟩
  · intro φ₁ φ₂ hφ
    have hstage : ∀ j : J,
        s.app j ≫ CommRingCat.ofHom φ₁.toRingHom =
          s.app j ≫ CommRingCat.ofHom φ₂.toRingHom := by
      intro j
      apply CommRingCat.hom_ext
      exact eq_of_toBase_comp_eq P R A (t.app j).hom (hts j).1
        (φ₁.toRingHom.comp (s.app j).hom) (φ₂.toRingHom.comp (s.app j).hom)
        (by
          ext r
          have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at htsj
          change φ₁ ((s.app j).hom ((t.app j).hom r)) = φ₂ ((s.app j).hom ((t.app j).hom r))
          rw [htsj]
          exact (φ₁.commutes r).trans (φ₂.commutes r).symm)
        (by
          ext x
          exact DFunLike.congr_fun (congrArg AlgHom.toRingHom hφ) ((s.app j).hom x))
    have heq : CommRingCat.ofHom φ₁.toRingHom = CommRingCat.ofHom φ₂.toRingHom :=
      hs.hom_ext hstage
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom heq
  · intro ψ
    have hlift : ∀ j : J, ∃! g : F.obj j ⟶ CommRingCat.of (HenselizationAlong P R A),
        t.app j ≫ g = 𝟙 _ ∧
        g ≫ CommRingCat.ofHom (toBase P R A).toRingHom =
          s.app j ≫ CommRingCat.ofHom ψ.toRingHom := by
      intro j
      letI : Algebra (HenselizationAlong P R A) (F.obj j) := (t.app j).hom.toAlgebra
      have hP : P (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) (F.obj j))) :=
        (hts j).1
      let ψj : F.obj j →ₐ[HenselizationAlong P R A] A :=
        { toRingHom := ψ.toRingHom.comp (s.app j).hom
          commutes' r := by
            have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r
            simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at htsj
            change (s.app j).hom ((t.app j).hom r) =
              algebraMap (HenselizationAlong P R A) D r at htsj
            change ψ ((s.app j).hom ((t.app j).hom r)) = toBase P R A r
            rw [htsj]; exact ψ.commutes r }
      let e := algHomEquiv_of_mem_over P R A hP
      refine ⟨CommRingCat.ofHom (e.symm ψj).toRingHom, ⟨?_, ?_⟩, ?_⟩
      · ext r; exact (e.symm ψj).commutes r
      · ext x
        exact DFunLike.congr_fun (congrArg AlgHom.toRingHom (e.apply_symm_apply ψj)) x
      · intro g ⟨hg1, hg2⟩
        apply CommRingCat.hom_ext
        exact eq_of_toBase_comp_eq P R A (t.app j).hom (hts j).1 _ _
          (by
            ext r
            exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg1) r).trans
              ((e.symm ψj).commutes r).symm)
          (by
            ext x
            exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg2) x).trans
              (DFunLike.congr_fun
                (congrArg AlgHom.toRingHom (e.apply_symm_apply ψj)) x).symm)
    let g : ∀ j : J, F.obj j ⟶ CommRingCat.of (HenselizationAlong P R A) :=
      fun j ↦ (hlift j).choose
    have hg1 : ∀ j, t.app j ≫ g j = 𝟙 _ := fun j ↦ (hlift j).choose_spec.1.1
    have hg2 : ∀ j, g j ≫ CommRingCat.ofHom (toBase P R A).toRingHom =
        s.app j ≫ CommRingCat.ofHom ψ.toRingHom :=
      fun j ↦ (hlift j).choose_spec.1.2
    have hnat : ∀ {i j : J} (u : i ⟶ j), F.map u ≫ g j = g i := by
      intro i j u
      refine (hlift i).unique ⟨?_, ?_⟩ (hlift i).choose_spec.1
      · have htnat : t.app i ≫ F.map u = t.app j := by simpa using (t.naturality u).symm
        rw [← Category.assoc, htnat, hg1 j]; rfl
      · have hsnat : F.map u ≫ s.app j = s.app i := by simp [s.naturality u]
        rw [Category.assoc, hg2 j, ← Category.assoc, hsnat]
    let cDesc : Cocone F :=
      { pt := CommRingCat.of (HenselizationAlong P R A)
        ι := { app := g, naturality := fun _ _ u ↦ by simp [hnat u] } }
    let desc : CommRingCat.of D ⟶ CommRingCat.of (HenselizationAlong P R A) :=
      hs.desc cDesc
    have hdesc_comm : ∀ r : HenselizationAlong P R A, desc.hom (algebraMap _ D r) = r := by
      intro r
      obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
      have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at htsj
      have hfac :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hs.fac cDesc j)) ((t.app j).hom r)
      have hg1r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hg1 j)) r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_id] at hfac hg1r
      change (s.app j).hom ((t.app j).hom r) = algebraMap (HenselizationAlong P R A) D r at htsj
      change desc.hom ((s.app j).hom ((t.app j).hom r)) = (g j).hom ((t.app j).hom r) at hfac
      change (g j).hom ((t.app j).hom r) = r at hg1r
      rw [← htsj, hfac, hg1r]
    refine ⟨{ toRingHom := desc.hom, commutes' := hdesc_comm }, ?_⟩
    apply AlgHom.coe_ringHom_injective
    have htot : desc ≫ CommRingCat.ofHom (toBase P R A).toRingHom =
        CommRingCat.ofHom ψ.toRingHom := by
      apply hs.hom_ext; intro j
      rw [hs.fac_assoc, hg2 j]
    exact congrArg CommRingCat.Hom.hom htot

/-- **Universal bijection for `Ind-P` algebras over `H = H_P(R → A)`**: postcomposition with
`toBase : H → A` is a bijection `(D →ₐ[H] H) ≃ (D →ₐ[H] A)`. -/
def algHomEquiv_of_ind_over {D : Type u} [CommRing D]
    [Algebra (HenselizationAlong P R A) D]
    (hD : MorphismProperty.ind.{u} P
      (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) D))) :
    letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
    (D →ₐ[HenselizationAlong P R A] HenselizationAlong P R A) ≃
      (D →ₐ[HenselizationAlong P R A] A) :=
  Equiv.ofBijective _ (bijective_toBase_comp_of_ind_over P R A hD)

section Functoriality

variable (S : Type u) [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]

/-- Helper cocone defining `mapRingHom`. -/
def mapCocone :
    letI : Algebra R (HenselizationAlong P S A) :=
      Algebra.compHom (HenselizationAlong P S A) (algebraMap R S)
    Cocone (diagram P R A) := by
  letI : Algebra R (HenselizationAlong P S A) :=
    Algebra.compHom (HenselizationAlong P S A) (algebraMap R S)
  haveI : IsScalarTower R S (HenselizationAlong P S A) := .of_algebraMap_eq' rfl
  let toS (j : SmallModel.{u} (Index P R A)) :
      (diagram P R A).obj j ⟶ CommAlgCat.of R (HenselizationAlong P S A) := by
    let x := (equivSmallModel.{u} (Index P R A)).inverse.obj j
    let B : Type u := x.left.obj
    have hP : P (CommRingCat.ofHom (algebraMap S (S ⊗[R] B))) := by
      letI : Algebra B (S ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
      have hpo : IsPushout (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap R B))
          (CommRingCat.ofHom (algebraMap S (S ⊗[R] B)))
          (CommRingCat.ofHom (algebraMap B (S ⊗[R] B))) := by
        rw [CommRingCat.isPushout_iff_isPushout]
        exact Algebra.IsPushout.of_equiv (AlgEquiv.refl : S ⊗[R] B ≃ₐ[S] S ⊗[R] B) rfl
      exact P.of_isPushout hpo x.left.property
    let hSB : S ⊗[R] B →ₐ[S] A :=
      Algebra.TensorProduct.lift (Algebra.ofId S A) x.hom.hom fun _ _ ↦ Commute.all _ _
    let φ : B →ₐ[R] HenselizationAlong P S A :=
      ((ofObj P S A hP hSB).restrictScalars R).comp
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := B))
    exact CommAlgCat.ofHom φ
  have htoS_A : ∀ j (b : (diagram P R A).obj j),
      toBase P S A ((toS j).hom b) =
        ((equivSmallModel.{u} (Index P R A)).inverse.obj j).hom.hom b := by
    intro j b
    dsimp only [toS]
    change toBase P S A (ofObj P S A _ _ (1 ⊗ₜ[R] b)) = _
    rw [toBase_ofObj]
    change (Algebra.ofId S A 1) * _ = _
    simp
  have hnat : ∀ {i j : SmallModel.{u} (Index P R A)} (u : i ⟶ j),
      (diagram P R A).map u ≫ toS j = toS i := by
    intro i j u
    apply CommAlgCat.hom_ext
    apply AlgHom.coe_ringHom_injective
    let xi := (equivSmallModel.{u} (Index P R A)).inverse.obj i
    exact eq_of_toBase_comp_eq P S A (algebraMap R xi.left.obj) xi.left.property
      ((toS j).hom.toRingHom.comp ((diagram P R A).map u).hom.toRingHom)
      (toS i).hom.toRingHom
      (by
        ext r
        have h1 := ((diagram P R A).map u).hom.commutes r
        have h2 := (toS j).hom.commutes r
        have h3 := (toS i).hom.commutes r
        change (toS j).hom (((diagram P R A).map u).hom (algebraMap R _ r)) =
          (toS i).hom (algebraMap R _ r)
        rw [h1, h2, h3])
      (by
        ext b
        change toBase P S A ((toS j).hom (((diagram P R A).map u).hom b)) =
          toBase P S A ((toS i).hom b)
        rw [htoS_A j, htoS_A i]
        exact DFunLike.congr_fun
          (congrArg CommAlgCat.Hom.hom
            ((equivSmallModel.{u} (Index P R A)).inverse.map u).w) b)
  exact { pt := CommAlgCat.of R (HenselizationAlong P S A)
          ι := { app := toS, naturality := fun _ _ u ↦ by simpa using hnat u } }

/-- Functoriality of generalized `P`-Henselization along a factorization `R → S → A`:
there is a canonical ring homomorphism `H_P(R → A) →+* H_P(S → A)` over `R` and `A`. -/
def mapRingHom : HenselizationAlong P R A →+* HenselizationAlong P S A :=
  (colimit.desc (diagram P R A) (mapCocone P R A S)).hom.toRingHom

@[simp]
lemma toBase_map (x : HenselizationAlong P R A) :
    toBase P S A (mapRingHom P R A S x) = toBase P R A x := by
  letI : Algebra R (HenselizationAlong P S A) :=
    Algebra.compHom (HenselizationAlong P S A) (algebraMap R S)
  haveI : IsScalarTower R S (HenselizationAlong P S A) := .of_algebraMap_eq' rfl
  have htot :
      colimit.desc (diagram P R A) (mapCocone P R A S) ≫
        CommAlgCat.ofHom ((toBase P S A).restrictScalars R) =
      CommAlgCat.ofHom (toBase P R A) := by
    apply colimit.hom_ext; intro j
    rw [colimit.ι_desc_assoc]
    apply CommAlgCat.hom_ext; ext b
    change toBase P S A (ofObj P S A _ _ (1 ⊗ₜ[R] b)) =
      toBase P R A ((colimit.ι (diagram P R A) j).hom b)
    rw [toBase_ofObj]
    have h1 : toBase P R A ((colimit.ι (diagram P R A) j).hom b) =
        ((equivSmallModel.{u} (Index P R A)).inverse.obj j).hom.hom b :=
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (toBase_colimit_ι P R A j)) b
    rw [h1]
    change (Algebra.ofId S A 1) * _ = _
    simp
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom htot) x

@[simp]
lemma toBase_comp_mapRingHom :
    (toBase P S A).toRingHom.comp (mapRingHom P R A S) = (toBase P R A).toRingHom :=
  RingHom.ext (toBase_map P R A S)

lemma mapRingHom_algebraMap (r : R) :
    mapRingHom P R A S (algebraMap R (HenselizationAlong P R A) r) =
      algebraMap S (HenselizationAlong P S A) (algebraMap R S r) :=
  (colimit.desc (diagram P R A) (mapCocone P R A S)).hom.commutes r

/-- If `R → S` is `Ind-P`, then `H_P(R → A) → H_P(S → A)` is bijective. -/
theorem bijective_map_of_ind
    (hS : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R S))) :
    Function.Bijective (mapRingHom P R A S) := by
  let σ : S →ₐ[R] HenselizationAlong P R A :=
    (algHomEquiv_of_ind P R A hS).symm ((Algebra.ofId S A).restrictScalars R)
  have hσ_A : ∀ s : S, toBase P R A (σ s) = algebraMap S A s := fun s ↦
    DFunLike.congr_fun
      (congrArg AlgHom.toRingHom
        ((algHomEquiv_of_ind P R A hS).apply_symm_apply ((Algebra.ofId S A).restrictScalars R))) s
  letI : Algebra S (HenselizationAlong P R A) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower R S (HenselizationAlong P R A) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  let liftStagePair (j : SmallModel.{u} (Index P S A)) :
      { φ : (diagram P S A).obj j ⟶ CommAlgCat.of S (HenselizationAlong P R A) //
        ∀ c, toBase P R A (φ.hom c) =
          ((equivSmallModel.{u} (Index P S A)).inverse.obj j).hom.hom c } := by
    let x := (equivSmallModel.{u} (Index P S A)).inverse.obj j
    let C : Type u := x.left.obj
    let H := HenselizationAlong P R A
    have hP : P (CommRingCat.ofHom (algebraMap H (H ⊗[S] C))) := by
      letI : Algebra C (H ⊗[S] C) := Algebra.TensorProduct.rightAlgebra
      have hpo : IsPushout (CommRingCat.ofHom (algebraMap S H))
          (CommRingCat.ofHom (algebraMap S C))
          (CommRingCat.ofHom (algebraMap H (H ⊗[S] C)))
          (CommRingCat.ofHom (algebraMap C (H ⊗[S] C))) := by
        rw [CommRingCat.isPushout_iff_isPushout]
        exact Algebra.IsPushout.of_equiv (AlgEquiv.refl : H ⊗[S] C ≃ₐ[H] H ⊗[S] C) rfl
      exact P.of_isPushout hpo x.left.property
    letI : Algebra H A := (toBase P R A).toRingHom.toAlgebra
    haveI : IsScalarTower S H A :=
      IsScalarTower.of_algebraMap_eq fun s ↦ (hσ_A s).symm
    let v : H ⊗[S] C →ₐ[H] A :=
      Algebra.TensorProduct.lift (Algebra.ofId H A)
        { toRingHom := x.hom.hom.toRingHom, commutes' := fun s ↦ x.hom.hom.commutes s }
        fun _ _ ↦ Commute.all _ _
    let ret : H ⊗[S] C →ₐ[H] H := (algHomEquiv_of_mem_over P R A hP).symm v
    let φ : C →ₐ[S] H :=
      (ret.restrictScalars S).comp (Algebra.TensorProduct.includeRight (R := S) (A := H) (B := C))
    refine ⟨CommAlgCat.ofHom φ, fun c ↦ ?_⟩
    have h := DFunLike.congr_fun
      (congrArg AlgHom.toRingHom ((algHomEquiv_of_mem_over P R A hP).apply_symm_apply v))
      ((1 : H) ⊗ₜ[S] c)
    change toBase P R A (ret ((1 : H) ⊗ₜ[S] c)) = v ((1 : H) ⊗ₜ[S] c) at h
    have hv1 : v ((1 : H) ⊗ₜ[S] c) = x.hom.hom c := by
      change (Algebra.ofId H A 1) * x.hom.hom c = x.hom.hom c
      simp
    exact h.trans hv1
  let liftStage (j : SmallModel.{u} (Index P S A)) := (liftStagePair j).val
  have hlift_A : ∀ j (c : (diagram P S A).obj j),
      toBase P R A ((liftStage j).hom c) =
        ((equivSmallModel.{u} (Index P S A)).inverse.obj j).hom.hom c :=
    fun j c ↦ (liftStagePair j).property c
  have hnat : ∀ {i j : SmallModel.{u} (Index P S A)} (u : i ⟶ j),
      (diagram P S A).map u ≫ liftStage j = liftStage i := by
    intro i j u
    apply CommAlgCat.hom_ext
    apply AlgHom.coe_ringHom_injective
    let xi := (equivSmallModel.{u} (Index P S A)).inverse.obj i
    exact eq_of_toBase_comp_eq P R A (algebraMap S xi.left.obj) xi.left.property
      ((liftStage j).hom.toRingHom.comp ((diagram P S A).map u).hom.toRingHom)
      (liftStage i).hom.toRingHom
      (by
        ext s
        have h1 := ((diagram P S A).map u).hom.commutes s
        have h2 := (liftStage j).hom.commutes s
        have h3 := (liftStage i).hom.commutes s
        change (liftStage j).hom (((diagram P S A).map u).hom (algebraMap S _ s)) =
          (liftStage i).hom (algebraMap S _ s)
        rw [h1, h2, h3])
      (by
        ext c
        change toBase P R A ((liftStage j).hom (((diagram P S A).map u).hom c)) =
          toBase P R A ((liftStage i).hom c)
        rw [hlift_A j, hlift_A i]
        exact DFunLike.congr_fun
          (congrArg CommAlgCat.Hom.hom
            ((equivSmallModel.{u} (Index P S A)).inverse.map u).w) c)
  let ψCocone : Cocone (diagram P S A) :=
    { pt := CommAlgCat.of S (HenselizationAlong P R A)
      ι := { app := liftStage, naturality := fun _ _ u ↦ by simpa using hnat u } }
  let ψ : HenselizationAlong P S A →ₐ[S] HenselizationAlong P R A :=
    (colimit.desc (diagram P S A) ψCocone).hom
  have hψ_A : ∀ y : HenselizationAlong P S A, toBase P R A (ψ y) = toBase P S A y := by
    intro y
    have htot :
        colimit.desc (diagram P S A) ψCocone ≫
          CommAlgCat.ofHom
            ({ toRingHom := (toBase P R A).toRingHom
               commutes' := hσ_A } : HenselizationAlong P R A →ₐ[S] A) =
        CommAlgCat.ofHom (toBase P S A) := by
      apply colimit.hom_ext; intro j
      rw [colimit.ι_desc_assoc]
      apply CommAlgCat.hom_ext; ext c
      change toBase P R A ((liftStage j).hom c) =
        toBase P S A ((colimit.ι (diagram P S A) j).hom c)
      rw [hlift_A j]
      exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (toBase_colimit_ι P S A j)) c).symm
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom htot) y
  have hleft : Function.LeftInverse ψ (mapRingHom P R A S) := by
    intro x
    let comp_alg : HenselizationAlong P R A →ₐ[R] HenselizationAlong P R A :=
      { toRingHom := ψ.toRingHom.comp (mapRingHom P R A S)
        commutes' := fun r ↦ by
          change ψ (mapRingHom P R A S (algebraMap R _ r)) = algebraMap R _ r
          rw [mapRingHom_algebraMap, ψ.commutes]
          exact σ.commutes r }
    have heq : comp_alg = AlgHom.id R _ := by
      apply (algHomEquiv_of_ind P R A (ind_mem P R A)).injective
      ext z
      change toBase P R A (ψ (mapRingHom P R A S z)) = toBase P R A z
      rw [hψ_A, toBase_map]
    exact DFunLike.congr_fun heq x
  have hright : Function.RightInverse ψ (mapRingHom P R A S) := by
    intro y
    have hmapS : ∀ s : S,
        mapRingHom P R A S (σ s) = algebraMap S (HenselizationAlong P S A) s := by
      obtain ⟨J, _, _, F, t, s_ι, hs_colim, hts⟩ := hS
      have htot :
          CommRingCat.ofHom ((mapRingHom P R A S).comp σ.toRingHom) =
            CommRingCat.ofHom (algebraMap S (HenselizationAlong P S A)) := by
        apply hs_colim.hom_ext; intro j
        apply CommRingCat.hom_ext
        exact eq_of_toBase_comp_eq P S A (t.app j).hom (hts j).1 _ _
          (by
            ext r
            let r' : R := r
            have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r'
            simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at htsj
            change (s_ι.app j).hom ((t.app j).hom r') = algebraMap R S r' at htsj
            change mapRingHom P R A S (σ ((s_ι.app j).hom ((t.app j).hom r'))) =
              algebraMap S (HenselizationAlong P S A) ((s_ι.app j).hom ((t.app j).hom r'))
            rw [htsj, σ.commutes r', mapRingHom_algebraMap])
          (by
            ext x
            change toBase P S A (mapRingHom P R A S (σ ((s_ι.app j).hom x))) =
              toBase P S A (algebraMap S (HenselizationAlong P S A) ((s_ι.app j).hom x))
            rw [toBase_map, hσ_A, (toBase P S A).commutes])
      intro s
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom htot) s
    let mapS : HenselizationAlong P R A →ₐ[S] HenselizationAlong P S A :=
      { toRingHom := mapRingHom P R A S, commutes' := hmapS }
    have heq : mapS.comp ψ = AlgHom.id S _ := by
      apply (algHomEquiv_of_ind P S A (ind_mem P S A)).injective
      ext z
      change toBase P S A (mapRingHom P R A S (ψ z)) = toBase P S A z
      rw [toBase_map, hψ_A]
    exact DFunLike.congr_fun heq y
  exact ⟨hleft.injective, hright.surjective⟩

end Functoriality

end Definition

end HenselizationAlong

/-! ## Section 3: Generalized Henselization along a product of fields (`P ≥ isLocalIso`) -/

namespace HenselizationAlong

section ProductOfFields

variable (P : MorphismProperty CommRingCat.{u}) [GoodProperty P]
variable (R : Type u) [CommRing R]
variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [Algebra R (∀ i, K i)]

private lemma mem_maximal_of_mem_jacobson_bot {A : Type*} [CommRing A] {m : Ideal A} [m.IsMaximal]
    {x : A} (hx : x ∈ Ideal.jacobson (⊥ : Ideal A)) : x ∈ m := by
  rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hx
  exact hx (I := m) (show m.IsMaximal from inferInstance)

private lemma eq_zero_or_one_of_mul_self {F : Type*} [Field F] {x : F} (h : x * x = x) :
    x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (mul_left_cancel₀ hx (by rw [h, mul_one]))

private lemma isLocalIso_prod {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra.IsLocalIso A B] [Algebra.IsLocalIso A C] :
    ((algebraMap A B).prod (algebraMap A C)).IsLocalIso := by
  let fam : Fin 2 → Type u := Fin.cases B fun _ ↦ C
  letI : ∀ i, CommRing (fam i) :=
    Fin.cases (motive := fun i ↦ CommRing (fam i)) ‹CommRing B› fun _ ↦ ‹CommRing C›
  letI : ∀ i, Algebra A (fam i) :=
    Fin.cases (motive := fun i ↦ Algebra A (fam i)) ‹Algebra A B› fun _ ↦ ‹Algebra A C›
  haveI : ∀ i, Algebra.IsLocalIso A (fam i) :=
    Fin.cases (motive := fun i ↦ Algebra.IsLocalIso A (fam i)) ‹_› fun _ ↦ ‹_›
  haveI : Algebra.IsLocalIso A (∀ i, fam i) := Algebra.IsLocalIso.pi_of_finite A fam
  haveI : Algebra.IsLocalIso A (B × C) :=
    Algebra.IsLocalIso.of_algEquiv (AlgEquiv.piFinTwo A fam)
  exact RingHom.isLocalIso_algebraMap.mpr inferInstance

/-- Every element in the kernel of `toBase : H → ∏ K_i` lies in the Jacobson radical of `H`. -/
lemma ker_toBase_le_jacobson (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    RingHom.ker (toBase P R (∀ i, K i)).toRingHom ≤
      Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i))) := by
  let H := HenselizationAlong P R (∀ i, K i)
  let π := toBase P R (∀ i, K i)
  rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal]
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [← Ring.jacobson_eq_sInf_isMaximal, ← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  intro y
  have hx' : π x = 0 := hx
  have hxy : π (x * y) = 0 := by rw [map_mul, hx', zero_mul]
  have huy : IsUnit (π (x * y + 1)) := by
    rw [map_add, hxy, map_one, zero_add]; exact isUnit_one
  let uy : H →+* Localization.Away (x * y + 1) := algebraMap H (Localization.Away (x * y + 1))
  have hPy : P (CommRingCat.ofHom uy) := by
    apply hZar
    change uy.IsLocalIso
    rw [RingHom.isLocalIso_algebraMap]
    haveI : Algebra.IsStandardOpenImmersion H (Localization.Away (x * y + 1)) :=
      ⟨x * y + 1, inferInstance⟩
    infer_instance
  let vy : Localization.Away (x * y + 1) →+* (∀ i, K i) :=
    IsLocalization.Away.lift (x * y + 1) huy
  have hvy : vy.comp uy = π.toRingHom :=
    RingHom.ext fun z ↦ IsLocalization.Away.lift_eq (x * y + 1) huy z
  obtain ⟨sy, hsy, -⟩ := exists_retraction_of_mem P R (∀ i, K i) uy hPy vy hvy
  have hunit : IsUnit (uy (x * y + 1)) := IsLocalization.Away.algebraMap_isUnit (x * y + 1)
  have hmap := hunit.map sy
  rwa [← RingHom.comp_apply, hsy, RingHom.id_apply] at hmap

/-- For every `f : H`, there exists an idempotent `e : H` such that:
1. `e ∈ Ideal.span {f}` (so `f` is invertible on `eH`),
2. `∀ i, (π f i ≠ 0 → π e i = 1) ∧ (π f i = 0 → π e i = 0)`, and
3. `(1 - e) * f ∈ RingHom.ker π.toRingHom`. -/
theorem exists_idempotent_of_element (hZar : CommRingCat.isLocalIso.{u} ≤ P)
    (f : HenselizationAlong P R (∀ i, K i)) :
    ∃ e : HenselizationAlong P R (∀ i, K i),
      IsIdempotentElem e ∧ e ∈ Ideal.span ({f} : Set (HenselizationAlong P R (∀ i, K i))) ∧
      (∀ i, (toBase P R (∀ i, K i) f i ≠ 0 → toBase P R (∀ i, K i) e i = 1) ∧
        (toBase P R (∀ i, K i) f i = 0 → toBase P R (∀ i, K i) e i = 0)) ∧
      (1 - e) * f ∈ RingHom.ker (toBase P R (∀ i, K i)).toRingHom := by
  classical
  let H := HenselizationAlong P R (∀ i, K i)
  let π := toBase P R (∀ i, K i)
  -- Consider the étale/local-iso cover `H → H_f × H_{1-f}`.
  let L₁ := Localization.Away f
  let L₂ := Localization.Away (1 - f)
  let u : H →+* L₁ × L₂ := (algebraMap H L₁).prod (algebraMap H L₂)
  have hP : P (CommRingCat.ofHom u) := by
    apply hZar
    change u.IsLocalIso
    haveI : Algebra.IsStandardOpenImmersion H L₁ := ⟨f, inferInstance⟩
    haveI : Algebra.IsStandardOpenImmersion H L₂ := ⟨1 - f, inferInstance⟩
    exact isLocalIso_prod
  -- Define `v : L₁ × L₂ → ∏ K_i` coordinatewise: use `L₁` when `π f i ≠ 0`, `L₂` when `π f i = 0`.
  let vi (i : I) : L₁ × L₂ →+* K i :=
    if h : π f i ≠ 0 then
      (IsLocalization.Away.lift f (g := (Pi.evalRingHom K i).comp π.toRingHom)
        (isUnit_iff_ne_zero.mpr h)).comp (RingHom.fst L₁ L₂)
    else
      (IsLocalization.Away.lift (1 - f) (g := (Pi.evalRingHom K i).comp π.toRingHom)
        (isUnit_iff_ne_zero.mpr (by
          rw [RingHom.comp_apply, map_sub, map_one, Pi.evalRingHom_apply, Pi.sub_apply,
            Pi.one_apply]
          change 1 - π f i ≠ 0
          rw [not_not.mp h, sub_zero]
          exact one_ne_zero))).comp (RingHom.snd L₁ L₂)
  let v : L₁ × L₂ →+* (∀ i, K i) := Pi.ringHom vi
  have hv : v.comp u = π.toRingHom := by
    ext x i
    simp only [RingHom.comp_apply, Pi.ringHom_apply, v, u, RingHom.prod_apply, vi]
    split_ifs with h
    · exact IsLocalization.Away.lift_eq f
        (g := (Pi.evalRingHom K i).comp π.toRingHom) (isUnit_iff_ne_zero.mpr h) x
    · exact IsLocalization.Away.lift_eq (1 - f)
        (g := (Pi.evalRingHom K i).comp π.toRingHom)
        (isUnit_iff_ne_zero.mpr (by
          rw [RingHom.comp_apply, map_sub, map_one, Pi.evalRingHom_apply, Pi.sub_apply,
            Pi.one_apply]
          change 1 - π f i ≠ 0
          rw [not_not.mp h, sub_zero]
          exact one_ne_zero)) x
  obtain ⟨s, hs, hvs⟩ := exists_retraction_of_mem P R (∀ i, K i) u hP v hv
  let e : H := s (1, 0)
  have he_idem : IsIdempotentElem e := by
    change s (1, 0) * s (1, 0) = s (1, 0)
    rw [← map_mul]; simp
  have he_span : e ∈ Ideal.span ({f} : Set H) := by
    have hunit : IsUnit (algebraMap H L₁ f) := IsLocalization.Away.algebraMap_isUnit f
    obtain ⟨a, ha⟩ := hunit.exists_left_inv
    have hprod : (a, (0 : L₂)) * u f = (1, 0) := by
      ext
      · simpa [u] using ha
      · simp [u]
    have hs_eq : s (a, 0) * f = e := by
      calc s (a, 0) * f = s (a, 0) * s (u f) := by
              rw [← RingHom.comp_apply, hs, RingHom.id_apply]
        _ = s ((a, 0) * u f) := (map_mul s _ _).symm
        _ = e := by rw [hprod]
    rw [Ideal.mem_span_singleton]
    exact ⟨s (a, 0), by rw [mul_comm]; exact hs_eq.symm⟩
  have hπe : ∀ i, (π f i ≠ 0 → π e i = 1) ∧ (π f i = 0 → π e i = 0) := by
    intro i
    have h1 : π e = v (1, 0) := RingHom.congr_fun hvs (1, 0)
    constructor
    · intro hne
      rw [h1]
      simp only [v, Pi.ringHom_apply, vi, dif_pos hne, RingHom.comp_apply]
      exact map_one _
    · intro h0
      rw [h1]
      simp only [v, Pi.ringHom_apply, vi, dif_neg (not_not.mpr h0), RingHom.comp_apply]
      exact map_zero _
  have hker : (1 - e) * f ∈ RingHom.ker π.toRingHom := by
    rw [RingHom.mem_ker]
    ext i
    rw [map_mul, map_sub, map_one]
    change (1 - π e i) * π f i = 0
    rcases eq_or_ne (π f i) 0 with h | h
    · rw [h, mul_zero]
    · rw [(hπe i).1 h, sub_self, zero_mul]
  exact ⟨e, he_idem, he_span, hπe, hker⟩

/-- For `H = H_P(R → ∏ K_i)` with `isLocalIso ≤ P`, the Jacobson radical of `H` equals `ker π`. -/
theorem jacobson_eq_ker_toBase (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i))) =
      RingHom.ker (toBase P R (∀ i, K i)).toRingHom := by
  let H := HenselizationAlong P R (∀ i, K i)
  refine le_antisymm ?_ (ker_toBase_le_jacobson P R K hZar)
  intro f hf
  obtain ⟨e, he_idem, he_span, -, hker⟩ := exists_idempotent_of_element P R K hZar f
  have he_jac : e ∈ Ideal.jacobson (⊥ : Ideal H) := by
    rw [Ideal.mem_span_singleton] at he_span
    obtain ⟨c, rfl⟩ := he_span
    exact Ideal.mul_mem_right c _ hf
  have h1e_unit : IsUnit (1 - e) := by
    have := Ideal.mem_jacobson_bot.mp he_jac (-1)
    simpa [sub_eq_add_neg, add_comm] using this
  have he_zero : e = 0 := by
    have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_idem.eq, sub_self]
    exact h1e_unit.mul_right_eq_zero.mp h0
  rw [he_zero, sub_zero, one_mul] at hker
  exact hker

/-- Every element `f : H` admits an idempotent `e ∈ (f)` with `(1 - e) * f ∈ jacobson ⊥`. -/
lemma exists_idempotent_mul_mem_jacobson (hZar : CommRingCat.isLocalIso.{u} ≤ P)
    (f : HenselizationAlong P R (∀ i, K i)) :
    ∃ e : HenselizationAlong P R (∀ i, K i),
      IsIdempotentElem e ∧ e ∈ Ideal.span ({f} : Set (HenselizationAlong P R (∀ i, K i))) ∧
      (1 - e) * f ∈ Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i))) := by
  obtain ⟨e, h1, h2, -, h3⟩ := exists_idempotent_of_element P R K hZar f
  exact ⟨e, h1, h2, jacobson_eq_ker_toBase P R K hZar ▸ h3⟩

/-- For any maximal ideal `m` of `H`, if `e` is an idempotent with `e ∈ (f)` and
`(1 - e) * f ∈ jacobson ⊥`, then `f ∈ m ↔ e ∈ m`. -/
lemma mem_maximal_iff_idempotent {m : Ideal (HenselizationAlong P R (∀ i, K i))} [m.IsMaximal]
    {f e : HenselizationAlong P R (∀ i, K i)}
    (he_span : e ∈ Ideal.span ({f} : Set (HenselizationAlong P R (∀ i, K i))))
    (hker : (1 - e) * f ∈ Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i)))) :
    f ∈ m ↔ e ∈ m := by
  constructor
  · intro hf
    rw [Ideal.mem_span_singleton] at he_span
    obtain ⟨c, rfl⟩ := he_span
    exact Ideal.mul_mem_right c m hf
  · intro he
    have h1e : 1 - e ∉ m := fun h ↦
      m.ne_top_iff_one.mp ‹m.IsMaximal›.ne_top (by simpa using m.add_mem h he)
    have hmem : (1 - e) * f ∈ m := mem_maximal_of_mem_jacobson_bot hker
    exact (‹m.IsMaximal›.isPrime.mem_or_mem hmem).resolve_left h1e

/-- Every prime ideal of `H` containing `Ideal.jacobson ⊥` is maximal. -/
lemma isMaximal_of_jacobson_le (hZar : CommRingCat.isLocalIso.{u} ≤ P)
    {p : Ideal (HenselizationAlong P R (∀ i, K i))} [p.IsPrime]
    (hp : Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i))) ≤ p) : p.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨p.ne_top_iff_one.mp ‹p.IsPrime›.ne_top, fun J x hle hxp hxJ ↦ ?_⟩
  obtain ⟨e, -, he_span, -, hker⟩ := exists_idempotent_of_element P R K hZar x
  have hkerJ : (1 - e) * x ∈ p := hp (jacobson_eq_ker_toBase P R K hZar ▸ hker)
  have h1e_not : 1 - e ∉ p → x ∈ p := fun h ↦ (‹p.IsPrime›.mem_or_mem hkerJ).resolve_left h
  have h1e_mem : 1 - e ∈ p := by_contra fun h ↦ hxp (h1e_not h)
  have heJ : e ∈ J := by
    rw [Ideal.mem_span_singleton] at he_span
    obtain ⟨c, rfl⟩ := he_span
    exact Ideal.mul_mem_right c J hxJ
  have h1 : (1 - e) + e = 1 := sub_add_cancel 1 e
  rw [← h1]
  exact J.add_mem (hle h1e_mem) heJ

/-- For any maximal ideal `m` of `H = H_P(R → ∏ K_i)` (`isLocalIso ≤ P`), the localization map
`H → Hₘ` is surjective. -/
lemma surjective_algebraMap_localization_atPrime (hZar : CommRingCat.isLocalIso.{u} ≤ P)
    (m : Ideal (HenselizationAlong P R (∀ i, K i))) [m.IsMaximal] :
    Function.Surjective
      (algebraMap (HenselizationAlong P R (∀ i, K i)) (Localization.AtPrime m)) := by
  intro y
  obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
  obtain ⟨e, he_idem, he_span, hker⟩ := exists_idempotent_mul_mem_jacobson P R K hZar s
  have he_not : e ∉ m := mt (mem_maximal_iff_idempotent P R K he_span hker).mpr hs
  rw [Ideal.mem_span_singleton] at he_span
  obtain ⟨c, hcs⟩ := he_span
  refine ⟨a * c, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul,
    show a * c * s = a * e by rw [mul_assoc, mul_comm c s, ← hcs],
    IsLocalization.eq_iff_exists m.primeCompl]
  refine ⟨⟨e, he_not⟩, ?_⟩
  change e * (a * e) = e * a
  rw [← mul_assoc, mul_comm e a, mul_assoc, he_idem.eq, mul_comm]

/-- The closed points of `Spec H` are precisely `zeroLocus (Ideal.jacobson ⊥)`. -/
theorem zeroLocus_jacobson_eq_closedPoints (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    zeroLocus (Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i))) :
        Set (HenselizationAlong P R (∀ i, K i))) =
      closedPoints (PrimeSpectrum (HenselizationAlong P R (∀ i, K i))) := by
  ext p
  simp only [mem_zeroLocus, SetLike.coe_subset_coe, mem_closedPoints_iff,
    PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  constructor
  · intro h
    exact isMaximal_of_jacobson_le P R K hZar h
  · intro hmax
    haveI : p.asIdeal.IsMaximal := hmax
    intro x hx
    exact mem_maximal_of_mem_jacobson_bot hx

/-- `H = H_P(R → ∏ K_i)` is a **w-local ring** for any `P ≥ isLocalIso`. -/
theorem isWLocalRing (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    IsWLocalRing (HenselizationAlong P R (∀ i, K i)) := by
  let H := HenselizationAlong P R (∀ i, K i)
  refine ⟨⟨?_, ?_⟩⟩
  · intro q c₁ c₂ hc₁ hc₂ hq₁ hq₂
    haveI hm₁ : c₁.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal c₁).mp hc₁
    haveI hm₂ : c₂.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal c₂).mp hc₂
    have hle₁ : q.asIdeal ≤ c₁.asIdeal := (PrimeSpectrum.le_iff_specializes q c₁).mpr hq₁
    have hle₂ : q.asIdeal ≤ c₂.asIdeal := (PrimeSpectrum.le_iff_specializes q c₂).mpr hq₂
    ext f
    suffices ∀ (m₁ m₂ : Ideal H) [m₁.IsMaximal] [m₂.IsMaximal],
        q.asIdeal ≤ m₁ → q.asIdeal ≤ m₂ → ∀ f ∈ m₁, f ∈ m₂ by
      exact ⟨this c₁.asIdeal c₂.asIdeal hle₁ hle₂ f, this c₂.asIdeal c₁.asIdeal hle₂ hle₁ f⟩
    intro m₁ m₂ _ _ h1 h2 f hf
    obtain ⟨e, he_idem, he_span, hker⟩ := exists_idempotent_mul_mem_jacobson P R K hZar f
    have he₁ : e ∈ m₁ := (mem_maximal_iff_idempotent P R K he_span hker).mp hf
    have h1e_not₁ : 1 - e ∉ m₁ := fun h ↦
      m₁.ne_top_iff_one.mp ‹m₁.IsMaximal›.ne_top (by simpa using m₁.add_mem h he₁)
    have h1e_notq : 1 - e ∉ q.asIdeal := fun h ↦ h1e_not₁ (h1 h)
    have he_q : e ∈ q.asIdeal := by
      have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_idem.eq, sub_self]
      have h0q : (1 - e) * e ∈ q.asIdeal := by rw [h0]; exact q.asIdeal.zero_mem
      exact (q.isPrime.mem_or_mem h0q).resolve_left h1e_notq
    exact (mem_maximal_iff_idempotent P R K he_span hker).mpr (h2 he_q)
  · rw [← zeroLocus_jacobson_eq_closedPoints P R K hZar]
    exact isClosed_zeroLocus _

/-- `π : H → ∏ K_i` restricts to a bijection between idempotents of `H` and subsets of `I`. -/
theorem existsUnique_idempotent_of_subset (hZar : CommRingCat.isLocalIso.{u} ≤ P) (S : Set I) :
    ∃! e : HenselizationAlong P R (∀ i, K i),
      IsIdempotentElem e ∧ ∀ i, (i ∈ S → toBase P R (∀ i, K i) e i = 1) ∧
        (i ∉ S → toBase P R (∀ i, K i) e i = 0) := by
  classical
  let H := HenselizationAlong P R (∀ i, K i)
  let π := toBase P R (∀ i, K i)
  have huniq : ∀ e₁ e₂ : H, IsIdempotentElem e₁ → IsIdempotentElem e₂ →
      π e₁ = π e₂ → e₁ = e₂ := by
    intro e₁ e₂ h₁ h₂ hπ
    have hsub : e₁ - e₂ ∈ Ideal.jacobson (⊥ : Ideal H) := by
      rw [jacobson_eq_ker_toBase P R K hZar, RingHom.mem_ker, map_sub]
      change π e₁ - π e₂ = 0
      rw [hπ, sub_self]
    have hcube : (e₁ - e₂) * (1 - (e₁ - e₂) ^ 2) = 0 := by
      have he1 : e₁ * e₁ = e₁ := h₁.eq
      have he2 : e₂ * e₂ = e₂ := h₂.eq
      have h12 : (e₁ - e₂) ^ 3 = e₁ - e₂ := by
        calc (e₁ - e₂) ^ 3 = (e₁ * e₁ - 2 * e₁ * e₂ + e₂ * e₂) * (e₁ - e₂) := by ring
          _ = (e₁ - 2 * e₁ * e₂ + e₂) * (e₁ - e₂) := by rw [he1, he2]
          _ = e₁ * e₁ - 2 * (e₁ * e₁) * e₂ + 2 * e₁ * (e₂ * e₂) - e₂ * e₂ := by ring
          _ = e₁ - 2 * e₁ * e₂ + 2 * e₁ * e₂ - e₂ := by rw [he1, he2]
          _ = e₁ - e₂ := by ring
      calc (e₁ - e₂) * (1 - (e₁ - e₂) ^ 2) = (e₁ - e₂) - (e₁ - e₂) ^ 3 := by ring
        _ = 0 := by rw [h12, sub_self]
    have hunit : IsUnit (1 - (e₁ - e₂) ^ 2) := by
      have h := Ideal.mem_jacobson_bot.mp hsub (-(e₁ - e₂))
      rwa [show (e₁ - e₂) * -(e₁ - e₂) + 1 = 1 - (e₁ - e₂) ^ 2 by ring] at h
    exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hcube)
  let u : H →+* H × H := (algebraMap H H).prod (algebraMap H H)
  have hP : P (CommRingCat.ofHom u) := by
    apply hZar
    change u.IsLocalIso
    exact isLocalIso_prod
  let vi (i : I) : H × H →+* K i :=
    if i ∈ S then (Pi.evalRingHom K i).comp (π.toRingHom.comp (RingHom.fst H H))
    else (Pi.evalRingHom K i).comp (π.toRingHom.comp (RingHom.snd H H))
  let v : H × H →+* (∀ i, K i) := Pi.ringHom vi
  have hv : v.comp u = π.toRingHom := by
    ext x i
    simp only [RingHom.comp_apply, Pi.ringHom_apply, v, u, RingHom.prod_apply, vi,
      Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> rfl
  obtain ⟨s, -, hvs⟩ := exists_retraction_of_mem P R (∀ i, K i) u hP v hv
  have hs_π : ∀ i, (i ∈ S → π (s (1, 0)) i = 1) ∧ (i ∉ S → π (s (1, 0)) i = 0) := by
    intro i
    have h1 : π (s (1, 0)) = v (1, 0) := RingHom.congr_fun hvs (1, 0)
    constructor
    · intro hi
      rw [h1]
      simp only [v, Pi.ringHom_apply, vi, if_pos hi, RingHom.comp_apply, Pi.evalRingHom_apply]
      exact congrFun (map_one π.toRingHom) i
    · intro hi
      rw [h1]
      simp only [v, Pi.ringHom_apply, vi, if_neg hi, RingHom.comp_apply, Pi.evalRingHom_apply]
      exact congrFun (map_zero π.toRingHom) i
  refine ⟨s (1, 0), ⟨?_, hs_π⟩, ?_⟩
  · change s (1, 0) * s (1, 0) = s (1, 0)
    rw [← map_mul]; simp
  · intro e' ⟨he'_idem, he'_π⟩
    refine huniq e' (s (1, 0)) he'_idem
      (by change s (1, 0) * s (1, 0) = s (1, 0); rw [← map_mul]; simp) ?_
    ext i
    by_cases hi : i ∈ S
    · rw [(he'_π i).1 hi, (hs_π i).1 hi]
    · rw [(he'_π i).2 hi, (hs_π i).2 hi]

/-- `π₀(Spec H)` is **extremally disconnected** for `H = H_P(R → ∏ K_i)` (`isLocalIso ≤ P`). -/
theorem extremallyDisconnected_connectedComponents (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    ExtremallyDisconnected
      (_root_.ConnectedComponents (PrimeSpectrum (HenselizationAlong P R (∀ i, K i)))) := by
  classical
  let H := HenselizationAlong P R (∀ i, K i)
  let π := toBase P R (∀ i, K i)
  haveI : IsWLocalRing H := isWLocalRing P R K hZar
  suffices hED : ExtremallyDisconnected (closedPoints (PrimeSpectrum H)) by
    exact extremallyDisconnected_of_homeo
      (WLocalSpace.closedPointsHomeomorph (X := PrimeSpectrum H))
  refine ⟨fun U hU ↦ ?_⟩
  let clopen (e : H) : Set (closedPoints (PrimeSpectrum H)) :=
    { x | e ∉ x.val.asIdeal }
  let S : Set I :=
    { i | ∃ e : H, IsIdempotentElem e ∧ clopen e ⊆ U ∧ π e i = 1 }
  obtain ⟨eU, ⟨heU_idem, heU_π⟩, -⟩ :=
    existsUnique_idempotent_of_subset P R K hZar S
  have hclopen_open : ∀ e : H, IsOpen (clopen e) := fun e ↦
    (PrimeSpectrum.isOpen_basicOpen (a := e)).preimage continuous_subtype_val
  have hclopen_closed : ∀ e : H, IsIdempotentElem e → IsClosed (clopen e) := by
    intro e he
    have heq : clopen e = (Subtype.val ⁻¹' (zeroLocus ({1 - e} : Set H))) := by
      ext ⟨p, _⟩
      simp only [clopen, Set.mem_setOf_eq, Set.mem_preimage, mem_zeroLocus,
        Set.singleton_subset_iff, SetLike.mem_coe]
      constructor
      · intro hnot
        have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
        have h0p : (1 - e) * e ∈ p.asIdeal := by rw [h0]; exact p.asIdeal.zero_mem
        exact (p.isPrime.mem_or_mem h0p).resolve_right hnot
      · intro h1e he_mem
        exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
          (by simpa using p.asIdeal.add_mem h1e he_mem) isUnit_one)
    rw [heq]
    exact (isClosed_zeroLocus _).preimage continuous_subtype_val
  have hsub : U ⊆ clopen eU := by
    intro x hx
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVopen, rfl⟩ := hU
    obtain ⟨_, ⟨f, rfl⟩, hfx, hfV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hVopen x.val hx
    obtain ⟨e, he_idem, he_span, hker⟩ := exists_idempotent_mul_mem_jacobson P R K hZar f
    have hcl_eq : clopen e = { y : closedPoints (PrimeSpectrum H) | f ∉ y.val.asIdeal } := by
      ext y
      haveI : y.val.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal y.val).mp (mem_closedPoints_iff.mp y.2)
      simp only [clopen, Set.mem_setOf_eq, mem_maximal_iff_idempotent P R K he_span hker]
    have hcl_sub : clopen e ⊆ Subtype.val ⁻¹' V := by
      intro y hy
      rw [hcl_eq] at hy
      exact hfV hy
    have hprod_eq : e * eU = e := by
      have h1 : IsIdempotentElem (e * eU) := he_idem.mul heU_idem
      have he_val (i : I) : π e i = 0 ∨ π e i = 1 :=
        eq_zero_or_one_of_mul_self (by simpa [map_mul] using congrFun (congrArg π he_idem.eq) i)
      have hπ : ∀ i, (π e i = 1 → π (e * eU) i = 1) ∧ (π e i ≠ 1 → π (e * eU) i = 0) := by
        intro i
        constructor
        · intro h1'
          have hiS : i ∈ S := ⟨e, he_idem, hcl_sub, h1'⟩
          rw [map_mul, Pi.mul_apply, h1', (heU_π i).1 hiS, mul_one]
        · intro hne
          have h0 : π e i = 0 := (he_val i).resolve_right hne
          rw [map_mul, Pi.mul_apply, h0, zero_mul]
      have h2 : ∀ i, (π e i = 1 → π e i = 1) ∧ (π e i ≠ 1 → π e i = 0) := fun i ↦
        ⟨id, fun hne ↦ (he_val i).resolve_right hne⟩
      obtain ⟨_, _, huniqS⟩ := existsUnique_idempotent_of_subset P R K hZar { i | π e i = 1 }
      exact (huniqS (e * eU) ⟨h1, hπ⟩).trans (huniqS e ⟨he_idem, h2⟩).symm
    have hex : e ∉ x.val.asIdeal := by
      haveI : x.val.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal x.val).mp (mem_closedPoints_iff.mp x.2)
      exact mt (mem_maximal_iff_idempotent P R K he_span hker).mpr hfx
    intro heUx
    exact hex (hprod_eq ▸ Ideal.mul_mem_left _ e heUx)
  have hcl_eq_clopen : closure U = clopen eU := by
    refine le_antisymm (closure_minimal hsub (hclopen_closed eU heU_idem)) ?_
    intro x hx
    rw [mem_closure_iff]
    intro W hW hxW
    rw [isOpen_induced_iff] at hW
    obtain ⟨V, hVopen, rfl⟩ := hW
    obtain ⟨_, ⟨g, rfl⟩, hgx, hgV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hVopen x.val hxW
    obtain ⟨e', he'_idem, he'_span, hker'⟩ := exists_idempotent_mul_mem_jacobson P R K hZar g
    haveI : x.val.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x.val).mp (mem_closedPoints_iff.mp x.2)
    have he'x : e' ∉ x.val.asIdeal :=
      mt (mem_maximal_iff_idempotent P R K he'_span hker').mpr hgx
    have hprod_not : eU * e' ∉ x.val.asIdeal :=
      fun h ↦ (x.val.isPrime.mem_or_mem h).elim hx he'x
    have hprod_ne : π (eU * e') ≠ 0 := by
      intro h0
      have hjac : eU * e' ∈ Ideal.jacobson (⊥ : Ideal H) :=
        (jacobson_eq_ker_toBase P R K hZar).symm ▸ h0
      exact hprod_not (mem_maximal_of_mem_jacobson_bot hjac)
    obtain ⟨i, hi⟩ : ∃ i, π (eU * e') i ≠ 0 := Function.ne_iff.mp hprod_ne
    rw [map_mul, Pi.mul_apply] at hi
    have hi_eU : π eU i ≠ 0 := left_ne_zero_of_mul hi
    have hi_e' : π e' i ≠ 0 := right_ne_zero_of_mul hi
    have hiS : i ∈ S := by
      by_contra hnot
      exact hi_eU ((heU_π i).2 hnot)
    obtain ⟨e, -, he_sub, he_i⟩ := hiS
    have hee'_i : π (e * e') i ≠ 0 := by
      rw [map_mul, Pi.mul_apply, he_i, one_mul]; exact hi_e'
    have hee'_not_jac : e * e' ∉ Ideal.jacobson (⊥ : Ideal H) := by
      rw [jacobson_eq_ker_toBase P R K hZar, RingHom.mem_ker]
      intro h0; exact hee'_i (congrFun h0 i)
    rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hee'_not_jac
    push Not at hee'_not_jac
    obtain ⟨m, hm_max, hm_not⟩ := hee'_not_jac
    haveI : m.IsMaximal := hm_max
    let y : closedPoints (PrimeSpectrum H) :=
      ⟨⟨m, hm_max.isPrime⟩, mem_closedPoints_iff.mpr
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm_max)⟩
    have hy_e : e ∉ m := fun h ↦ hm_not (Ideal.mul_mem_right e' m h)
    have hy_e' : e' ∉ m := fun h ↦ hm_not (Ideal.mul_mem_left m e h)
    have hy_g : g ∉ m := mt (mem_maximal_iff_idempotent P R K he'_span hker').mp hy_e'
    exact ⟨y, hgV hy_g, he_sub hy_e⟩
  rw [hcl_eq_clopen]
  exact hclopen_open eU

/-- If `P ≤ CommRingCat.etale` and every prime ideal of `R` is the kernel of some coordinate
`R → K i`, then `H_P(R → ∏ K_i)` is faithfully flat over `R`. -/
theorem faithfullyFlat_of_exists_comap (hEt : P ≤ CommRingCat.etale.{u})
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i : I,
      RingHom.ker ((Pi.evalRingHom K i).comp (algebraMap R (∀ i, K i))) = p.asIdeal) :
    Module.FaithfullyFlat R (HenselizationAlong P R (∀ i, K i)) := by
  let H := HenselizationAlong P R (∀ i, K i)
  let π := toBase P R (∀ i, K i)
  haveI : Algebra.IndEtale R H := by
    rw [← RingHom.IndEtale.algebraMap_iff, RingHom.IndEtale.iff_ind_etale]
    exact MorphismProperty.ind_mono hEt _ (ind_mem P R (∀ i, K i))
  haveI : Module.Flat R H := inferInstance
  rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨RingHom.flat_algebraMap_iff.mpr inferInstance, fun p ↦ ?_⟩
  obtain ⟨i, hi⟩ := hsurj p
  let φ : H →+* K i := (Pi.evalRingHom K i).comp π.toRingHom
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  refine ⟨⟨RingHom.ker φ, inferInstance⟩, ?_⟩
  ext r
  change r ∈ (RingHom.ker φ).comap (algebraMap R H) ↔ r ∈ p.asIdeal
  rw [← hi, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  simp only [φ, RingHom.comp_apply, Pi.evalRingHom_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes]

end ProductOfFields

/-! ## Section 4: Ind-Zariski cover (`ZariskizationCover`) -/

section IndZariskiCover

variable (R : Type u) [CommRing R]

/-- The generalized Zariskization of `R` along `R → ∏_{p ∈ Spec R} κ(p)`:
the filtered colimit of all local-isomorphism `R`-algebras mapping to the product of all
residue fields of `R`. -/
def ZariskizationCover : Type u :=
  HenselizationAlong CommRingCat.isLocalIso.{u} R (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField)

instance : CommRing (ZariskizationCover R) :=
  inferInstanceAs (CommRing (HenselizationAlong CommRingCat.isLocalIso.{u} R _))

instance : Algebra R (ZariskizationCover R) :=
  inferInstanceAs (Algebra R (HenselizationAlong CommRingCat.isLocalIso.{u} R _))

instance : Algebra.IndZariski R (ZariskizationCover R) :=
  indZariski R (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField)

instance : Module.FaithfullyFlat R (ZariskizationCover R) := by
  refine faithfullyFlat_of_exists_comap CommRingCat.isLocalIso.{u} R
    (fun p : PrimeSpectrum R ↦ p.asIdeal.ResidueField) CommRingCat.isLocalIso_le_etale fun p ↦ ?_
  refine ⟨p, ?_⟩
  ext r
  simp only [RingHom.mem_ker, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.algebraMap_apply]
  exact Ideal.algebraMap_residueField_eq_zero

instance : IsWLocalRing (ZariskizationCover R) :=
  isWLocalRing CommRingCat.isLocalIso.{u} R
    (fun p : PrimeSpectrum R ↦ p.asIdeal.ResidueField) le_rfl

instance :
    ExtremallyDisconnected (_root_.ConnectedComponents (PrimeSpectrum (ZariskizationCover R))) :=
  extremallyDisconnected_connectedComponents CommRingCat.isLocalIso.{u} R
    (fun p : PrimeSpectrum R ↦ p.asIdeal.ResidueField) le_rfl

end IndZariskiCover

/-! ## Section 5: Generalized Henselization along a product of algebraically closed fields &
W-contractible cover -/

section ProductOfAlgClosed

variable (R : Type u) [CommRing R]
variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
  [Algebra R (∀ i, K i)]

/-- **Direct retraction property**: for `H = H_{etale}(R → ∏ K_i)` with each `K_i` algebraically
closed, EVERY faithfully flat ind-étale `H`-algebra `D` admits a retraction `D →+* H`. -/
theorem exists_retraction_of_indEtale_faithfullyFlat
    (D : Type u) [CommRing D]
    [Algebra (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)) D]
    [Algebra.IndEtale (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)) D]
    [Module.FaithfullyFlat (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)) D] :
    ∃ f : D →+* HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i),
      f.comp (algebraMap (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)) D) =
        RingHom.id _ := by
  classical
  let H := HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)
  let π := toBase CommRingCat.etale.{u} R (∀ i, K i)
  letI : Algebra H (∀ i, K i) := π.toRingHom.toAlgebra
  have hcoord : ∀ i : I, ∃ vi : D →+* K i,
      vi.comp (algebraMap H D) = (Pi.evalRingHom K i).comp π.toRingHom := by
    intro i
    let πi : H →+* K i := (Pi.evalRingHom K i).comp π.toRingHom
    set p : PrimeSpectrum H := ⟨RingHom.ker πi, RingHom.ker_isPrime πi⟩
    haveI : p.asIdeal.IsPrime := p.isPrime
    obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := D) p
    haveI hlo : q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
    letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
    haveI : Algebra.IsSeparable p.asIdeal.ResidueField q.asIdeal.ResidueField :=
      Algebra.IndEtale.isSeparable_residueField H D p.asIdeal q.asIdeal
    haveI : Algebra.IsAlgebraic p.asIdeal.ResidueField q.asIdeal.ResidueField := inferInstance
    let ιp : p.asIdeal.ResidueField →+* K i :=
      Ideal.ResidueField.lift p.asIdeal πi (fun _ h ↦ h) (fun _ h ↦ isUnit_iff_ne_zero.mpr h)
    letI : Algebra p.asIdeal.ResidueField (K i) := ιp.toAlgebra
    let ιq : q.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField] K i := IsAlgClosed.lift
    refine ⟨ιq.toRingHom.comp (algebraMap D q.asIdeal.ResidueField), ?_⟩
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hcomm : algebraMap D q.asIdeal.ResidueField (algebraMap H D x) =
        algebraMap p.asIdeal.ResidueField q.asIdeal.ResidueField
          (algebraMap H p.asIdeal.ResidueField x) :=
      ((IsScalarTower.algebraMap_apply H p.asIdeal.ResidueField q.asIdeal.ResidueField x).symm.trans
        (IsScalarTower.algebraMap_apply H D q.asIdeal.ResidueField x)).symm
    rw [hcomm, ιq.commutes]
    change ιp (algebraMap H p.asIdeal.ResidueField x) = πi x
    exact Ideal.ResidueField.lift_algebraMap p.asIdeal πi _ _ x
  let v : D →ₐ[H] (∀ i, K i) :=
    { toRingHom := Pi.ringHom (fun i ↦ (hcoord i).choose)
      commutes' := fun x ↦ by
        ext i
        exact RingHom.congr_fun (hcoord i).choose_spec x }
  have hD : MorphismProperty.ind.{u} CommRingCat.etale.{u}
      (CommRingCat.ofHom (algebraMap H D)) := by
    rwa [← RingHom.IndEtale.iff_ind_etale, RingHom.IndEtale.algebraMap_iff]
  let f : D →ₐ[H] H := (algHomEquiv_of_ind_over CommRingCat.etale.{u} R (∀ i, K i) hD).symm v
  exact ⟨f.toRingHom, f.comp_algebraMap⟩

omit [∀ i, IsAlgClosed (K i)] in
/-- `(H, Ideal.jacobson ⊥)` is a Henselian pair. -/
theorem henselianRing_jacobson :
    HenselianRing (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i))
      (Ideal.jacobson (⊥ : Ideal (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)))) := by
  let H := HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)
  let π := toBase CommRingCat.etale.{u} R (∀ i, K i)
  refine henselian_if_exists_section H (Ideal.jacobson (⊥ : Ideal H))
    (Ideal.jacobson_bot (R := H) ▸ le_rfl) fun C _ _ _ g ↦ ?_
  have hker : Ideal.jacobson (⊥ : Ideal H) = RingHom.ker π.toRingHom :=
    jacobson_eq_ker_toBase CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale
  let πbar : H ⧸ Ideal.jacobson (⊥ : Ideal H) →+* (∀ i, K i) :=
    Ideal.Quotient.lift (Ideal.jacobson (⊥ : Ideal H)) π.toRingHom
      (fun _ h ↦ RingHom.mem_ker.mp (hker ▸ h))
  have hπbar_inj : Function.Injective πbar := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hker, RingHom.mem_ker]
    exact hx
  let v : C →+* (∀ i, K i) := πbar.comp g.toRingHom
  have hv : v.comp (algebraMap H C) = π.toRingHom :=
    RingHom.ext fun x ↦ by
      change πbar (g (algebraMap H C x)) = π x
      rw [g.commutes]
      rfl
  have hC : CommRingCat.etale.{u} (CommRingCat.ofHom (algebraMap H C)) := by
    change (algebraMap H C).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  obtain ⟨s, hs1, hs2⟩ := exists_retraction_of_mem CommRingCat.etale.{u} R (∀ i, K i)
    (algebraMap H C) hC v hv
  refine ⟨{ toRingHom := s, commutes' := fun x ↦ RingHom.congr_fun hs1 x }, ?_⟩
  ext c
  apply hπbar_inj
  exact RingHom.congr_fun hs2 c

omit [∀ i, IsAlgClosed (K i)] in
/-- For every maximal ideal `m` of `H = H_{etale}(R → ∏ K_i)`, the localization `Hₘ` is a
Henselian local ring. -/
theorem henselianLocalRing_localization
    (m : Ideal (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i))) [m.IsMaximal] :
    HenselianLocalRing (Localization.AtPrime m) := by
  classical
  let H := HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)
  haveI : Nontrivial H :=
    ⟨⟨0, 1, fun h ↦ ‹m.IsMaximal›.ne_top
      (Ideal.eq_top_of_isUnit_mem m (h ▸ m.zero_mem) isUnit_one)⟩⟩
  haveI : HenselianRing H (Ideal.jacobson (⊥ : Ideal H)) := henselianRing_jacobson R K
  refine HenselianLocalRing.mk fun p hp_monic a₀ ha₀_mem ha₀_unit ↦ ?_
  by_cases hdeg : p.natDegree = 0
  · exfalso
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hdeg
    rw [hp1, Polynomial.eval_one] at ha₀_mem
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ ha₀_mem isUnit_one)
  have hsurj : Function.Surjective (algebraMap H (Localization.AtPrime m)) :=
    surjective_algebraMap_localization_atPrime CommRingCat.etale.{u} R K
      CommRingCat.isLocalIso_le_etale m
  obtain ⟨b₀, hb₀⟩ := hsurj a₀
  let coeffLift (k : ℕ) : H :=
    if k = p.natDegree then 1
    else if k < p.natDegree then (hsurj (p.coeff k)).choose
    else 0
  let f : Polynomial H := ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (coeffLift k)
  have hf_map : f.map (algebraMap H (Localization.AtPrime m)) = p := by
    ext k
    simp only [f, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range, coeffLift]
    split_ifs with hk1 hk2 hk3
    · rw [hk2, map_one, hp_monic.coeff_natDegree]
    · exact (hsurj (p.coeff k)).choose_spec
    · omega
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hf_deg : f.natDegree = p.natDegree := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · rw [← hf_map]; exact Polynomial.natDegree_map_le
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range, Nat.lt_succ_self, ↓reduceIte, coeffLift]
  have hfb₀ : f.eval b₀ ∈ m := by
    have h1 : algebraMap H (Localization.AtPrime m) (f.eval b₀) = p.eval a₀ := by
      rw [← hb₀, ← hf_map, Polynomial.eval_map_apply]
    have h2 : algebraMap H (Localization.AtPrime m) (f.eval b₀) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime m) := h1 ▸ ha₀_mem
    rwa [← Localization.AtPrime.under_maximalIdeal (I := m), Ideal.mem_comap]
  have hf'b₀ : f.derivative.eval b₀ ∉ m := by
    have h1 : algebraMap H (Localization.AtPrime m) (f.derivative.eval b₀) =
        p.derivative.eval a₀ := by
      rw [← hb₀, ← hf_map, Polynomial.derivative_map, Polynomial.eval_map_apply]
    intro hmem
    have h2 : p.derivative.eval a₀ ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
      rw [← h1]
      rwa [← Localization.AtPrime.under_maximalIdeal (I := m), Ideal.mem_comap] at hmem
    exact IsLocalRing.notMem_maximalIdeal.mpr ha₀_unit h2
  obtain ⟨e₁, he₁_idem, he₁_span, hker₁⟩ :=
    exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale
      (f.eval b₀)
  obtain ⟨e', he'_idem, he'_span, hker'⟩ :=
    exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale
      (f.derivative.eval b₀)
  have he₁_mem : e₁ ∈ m :=
    (mem_maximal_iff_idempotent CommRingCat.etale.{u} R K he₁_span hker₁).mp hfb₀
  have he'_not : e' ∉ m :=
    mt (mem_maximal_iff_idempotent CommRingCat.etale.{u} R K he'_span hker').mpr hf'b₀
  let e₂ : H := e' * (1 - e₁)
  have he₂_idem : IsIdempotentElem e₂ := he'_idem.mul he₁_idem.one_sub
  have he₂_not : e₂ ∉ m := by
    intro h
    have h1e₁ : 1 - e₁ ∉ m := fun h1 ↦
      ‹m.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem h1 he₁_mem)
        isUnit_one)
    exact (‹m.IsMaximal›.isPrime.mem_or_mem h).elim he'_not h1e₁
  let g : Polynomial H :=
    (Polynomial.X - Polynomial.C b₀) *
      (Polynomial.X - Polynomial.C b₀ + 1) ^ (p.natDegree - 1)
  have hg_monic : g.Monic :=
    (Polynomial.monic_X_sub_C b₀).mul ((Polynomial.monic_X_sub_C b₀).add_of_left
      (by
        rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]
        exact WithBot.coe_lt_coe.mpr zero_lt_one) |>.pow _)
  have hg_deg : g.natDegree = p.natDegree := by
    have hlin : (Polynomial.X - Polynomial.C b₀ + 1 : Polynomial H).Monic :=
      (Polynomial.monic_X_sub_C b₀).add_of_left
        (by rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]
            exact WithBot.coe_lt_coe.mpr zero_lt_one)
    have hlin_deg : (Polynomial.X - Polynomial.C b₀ + 1 : Polynomial H).natDegree = 1 := by
      have hsub : Polynomial.X - Polynomial.C b₀ + 1 = Polynomial.X - Polynomial.C (b₀ - 1) := by
        rw [map_sub, map_one]; ring
      rw [hsub, Polynomial.natDegree_X_sub_C]
    rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C b₀) (hlin.pow _),
      Polynomial.natDegree_X_sub_C, hlin.natDegree_pow, hlin_deg, mul_one]
    omega
  have hg_eval : g.eval b₀ = 0 := by simp [g]
  have hg'_eval : g.derivative.eval b₀ = 1 := by
    simp [g, Polynomial.derivative_mul]
  let ftilde : Polynomial H := Polynomial.C e₂ * f + Polynomial.C (1 - e₂) * g
  have hftilde_monic : ftilde.Monic := by
    have hle : ftilde.natDegree ≤ p.natDegree := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hf_deg.le
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hg_deg.le
    have hcoeff : ftilde.coeff p.natDegree = 1 := by
      simp only [ftilde, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        show f.coeff p.natDegree = 1 from hf_deg ▸ hf_monic.coeff_natDegree,
        show g.coeff p.natDegree = 1 from hg_deg ▸ hg_monic.coeff_natDegree,
        mul_one, add_sub_cancel]
    have hdeg_eq : ftilde.natDegree = p.natDegree :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff]
  have hftilde_eval : ftilde.eval b₀ ∈ Ideal.jacobson (⊥ : Ideal H) := by
    simp only [ftilde, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hg_eval,
      mul_zero, add_zero, e₂, mul_assoc]
    exact Ideal.mul_mem_left _ e' hker₁
  have hftilde'_unit : IsUnit (ftilde.derivative.eval b₀) := by
    have h1 : ftilde.derivative.eval b₀ = e₂ * f.derivative.eval b₀ + (1 - e₂) := by
      simp [ftilde, Polynomial.derivative_add, hg'_eval]
    rw [h1]
    rw [Ideal.mem_span_singleton] at he'_span
    obtain ⟨c, hce'⟩ := he'_span
    have hmul : (e₂ * f.derivative.eval b₀ + (1 - e₂)) * (e₂ * c + (1 - e₂)) = 1 := by
      have h2 : e₂ * f.derivative.eval b₀ * (e₂ * c) = e₂ := by
        have he₂e' : e₂ * e' = e₂ := by
          dsimp only [e₂]; rw [mul_right_comm, he'_idem.eq]
        calc e₂ * f.derivative.eval b₀ * (e₂ * c)
            = (e₂ * e₂) * (f.derivative.eval b₀ * c) := by ring
          _ = e₂ * e' := by rw [he₂_idem.eq, ← hce']
          _ = e₂ := he₂e'
      have h0 : e₂ * (1 - e₂) = 0 := by rw [mul_sub, mul_one, he₂_idem.eq, sub_self]
      have h12 : (1 - e₂) * (1 - e₂) = 1 - e₂ := he₂_idem.one_sub.eq
      calc (e₂ * f.derivative.eval b₀ + (1 - e₂)) * (e₂ * c + (1 - e₂))
          = e₂ * f.derivative.eval b₀ * (e₂ * c) +
              (e₂ * (1 - e₂)) * (f.derivative.eval b₀ + c) + (1 - e₂) * (1 - e₂) := by ring
        _ = e₂ + 0 + (1 - e₂) := by rw [h2, h0, zero_mul, h12]
        _ = 1 := by ring
    exact ⟨⟨_, e₂ * c + (1 - e₂), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  obtain ⟨a, ha_root, ha_diff⟩ :=
    HenselianRing.is_henselian ftilde hftilde_monic b₀ hftilde_eval
      (hftilde'_unit.map (Ideal.Quotient.mk _))
  refine ⟨algebraMap H (Localization.AtPrime m) a, ?_, ?_⟩
  · have he₂_one : algebraMap H (Localization.AtPrime m) e₂ = 1 := by
      rw [← map_one (algebraMap H (Localization.AtPrime m)),
        IsLocalization.eq_iff_exists m.primeCompl]
      exact ⟨⟨e₂, he₂_not⟩, by change e₂ * e₂ = e₂ * 1; rw [he₂_idem.eq, mul_one]⟩
    have hmap_eq : ftilde.map (algebraMap H (Localization.AtPrime m)) = p := by
      rw [← hf_map]
      simp [ftilde, he₂_one]
    rw [Polynomial.IsRoot.def, ← hmap_eq, Polynomial.eval_map_apply,
      Polynomial.IsRoot.def.mp ha_root, map_zero]
  · rw [← hb₀, ← map_sub]
    have hmem : a - b₀ ∈ m := mem_maximal_of_mem_jacobson_bot ha_diff
    rwa [← Localization.AtPrime.under_maximalIdeal (I := m), Ideal.mem_comap] at hmem

/-- For every maximal ideal `m` of `H = H_{etale}(R → ∏ K_i)` (with each `K_i` algebraically
closed), the residue field of `Hₘ` is separably closed. -/
theorem isSepClosed_residueField_localization
    (m : Ideal (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i))) [m.IsMaximal] :
    IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime m)) := by
  classical
  let H := HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)
  let π := toBase CommRingCat.etale.{u} R (∀ i, K i)
  letI : Field (H ⧸ m) := Ideal.Quotient.field m
  let eRes : (H ⧸ m) ≃+* IsLocalRing.ResidueField (Localization.AtPrime m) :=
    (Ideal.quotEquivOfEq
      (Localization.AtPrime.under_maximalIdeal (I := m)).symm).trans
      (RingEquiv.ofBijective _ (by
        have hsurj : Function.Surjective
            (Ideal.Quotient.lift ((IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap
                (algebraMap H (Localization.AtPrime m)))
              ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Localization.AtPrime m))).comp
                (algebraMap H (Localization.AtPrime m)))
              (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr h)) := by
          intro y
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨a, rfl⟩ := surjective_algebraMap_localization_atPrime CommRingCat.etale.{u} R K
            CommRingCat.isLocalIso_le_etale m z
          exact ⟨Ideal.Quotient.mk _ a, rfl⟩
        haveI : ((IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap
            (algebraMap H (Localization.AtPrime m))).IsMaximal := by
          rw [← Ideal.under_def, Localization.AtPrime.under_maximalIdeal]
          exact ‹m.IsMaximal›
        letI : Field (H ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap
            (algebraMap H (Localization.AtPrime m))) := Ideal.Quotient.field _
        refine ⟨RingHom.injective _, hsurj⟩))
  suffices h : IsSepClosed (H ⧸ m) from IsSepClosed.of_ringEquiv eRes
  refine IsSepClosed.of_exists_root (H ⧸ m) fun p hp_monic hp_irr hp_sep ↦ ?_
  have hp_pos : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp_irr)
  let coeffLift (k : ℕ) : H :=
    if k = p.natDegree then 1
    else if k < p.natDegree then (Ideal.Quotient.mk_surjective (p.coeff k)).choose
    else 0
  let f : Polynomial H := ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (coeffLift k)
  have hf_map : f.map (Ideal.Quotient.mk m) = p := by
    ext k
    rw [Polynomial.coeff_map]
    have hcoeff : f.coeff k = if k ∈ Finset.range (p.natDegree + 1) then coeffLift k else 0 := by
      simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    rw [hcoeff]
    simp only [Finset.mem_range, coeffLift]
    split_ifs with hk1 hk2 hk3
    · rw [hk2, map_one, hp_monic.coeff_natDegree]
    · exact (Ideal.Quotient.mk_surjective (p.coeff k)).choose_spec
    · omega
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hf_deg : f.natDegree = p.natDegree := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · rw [← hf_map]; exact Polynomial.natDegree_map_le
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range, Nat.lt_succ_self, ↓reduceIte, coeffLift]
  obtain ⟨u₀, v₀, huv₀⟩ := hp_sep
  obtain ⟨u, hu⟩ := Polynomial.map_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective u₀
  obtain ⟨v, hv⟩ := Polynomial.map_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective v₀
  let r : Polynomial H := u * f + v * f.derivative - 1
  have hr_mem : ∀ k, r.coeff k ∈ m := by
    intro k
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
    have hrmap : r.map (Ideal.Quotient.mk m) = 0 := by
      simp only [r, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one]
      rw [← Polynomial.derivative_map, hu, hv, hf_map, huv₀, sub_self]
    rw [hrmap, Polynomial.coeff_zero]
  let N := r.natDegree + 1
  let eCoeff (k : Fin N) : H :=
    (exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale
      (r.coeff k.1)).choose
  have heCoeff_spec (k : Fin N) :=
    (exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale
      (r.coeff k.1)).choose_spec
  let e₂ : H := ∏ k : Fin N, (1 - eCoeff k)
  have he₂_idem : IsIdempotentElem e₂ := by
    have : ∀ (s : Finset (Fin N)), IsIdempotentElem (∏ k ∈ s, (1 - eCoeff k)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [IsIdempotentElem]
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        exact (heCoeff_spec a).1.one_sub.mul ih
    exact this Finset.univ
  have he₂_not : e₂ ∉ m := by
    intro hmem
    obtain ⟨k, -, hk⟩ := ‹m.IsMaximal›.isPrime.prod_mem_iff.mp hmem
    have hek : eCoeff k ∈ m :=
      (mem_maximal_iff_idempotent CommRingCat.etale.{u} R K
        (heCoeff_spec k).2.1 (heCoeff_spec k).2.2).mp (hr_mem k.1)
    exact ‹m.IsMaximal›.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem hk hek) isUnit_one)
  have hroot_coord : ∀ i : I, π e₂ i ≠ 0 →
      ∃ α : K i, Polynomial.eval α (f.map ((Pi.evalRingHom K i).comp π.toRingHom)) = 0 ∧
        Polynomial.eval α (f.derivative.map ((Pi.evalRingHom K i).comp π.toRingHom)) ≠ 0 := by
    intro i hi
    let πi : H →+* K i := (Pi.evalRingHom K i).comp π.toRingHom
    have hrmap : r.map πi = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hk : k < N
      · have hprod : e₂ * r.coeff k ∈ Ideal.jacobson (⊥ : Ideal H) := by
          have hdvd : (1 - eCoeff ⟨k, hk⟩) ∣ e₂ :=
            Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin N))
          obtain ⟨d, hd⟩ := hdvd
          rw [hd, mul_right_comm]
          exact Ideal.mul_mem_right d _ (heCoeff_spec ⟨k, hk⟩).2.2
        have hker0 : π (e₂ * r.coeff k) = 0 :=
          RingHom.mem_ker.mp
            ((jacobson_eq_ker_toBase CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale) ▸
              hprod)
        have h0 : π e₂ i * πi (r.coeff k) = 0 := by
          simpa [πi, map_mul] using congrFun hker0 i
        exact (mul_eq_zero.mp h0).resolve_left hi
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hcop : IsCoprime (f.map πi) (f.map πi).derivative := by
      refine ⟨u.map πi, v.map πi, ?_⟩
      have h1 : (u * f + v * f.derivative - 1).map πi = 0 := hrmap
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        ← Polynomial.derivative_map, sub_eq_zero] at h1
      exact h1
    have hfi_monic : (f.map πi).Monic := hf_monic.map πi
    have hfi_deg : (f.map πi).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hfi_monic.ne_zero, hf_monic.natDegree_map πi, hf_deg]
      exact_mod_cast Nat.ne_of_gt hp_pos
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map πi) hfi_deg
    refine ⟨α, hα, fun hα' ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := hcop
    have h1 := congrArg (Polynomial.eval α) hab
    have hα'' : Polynomial.eval α (f.derivative.map πi) = 0 := hα'
    rw [Polynomial.derivative_map] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.IsRoot.def.mp hα, hα'', mul_zero, add_zero] at h1
    exact zero_ne_one h1
  let B := Henselian.EtaleRootAlgebra f
  let uEt : H →+* B × H := (algebraMap H B).prod (algebraMap H H)
  have hPEt : CommRingCat.etale.{u} (CommRingCat.ofHom uEt) := by
    change (algebraMap H (B × H)).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  let vi (i : I) : B × H →+* K i :=
    if h : π e₂ i ≠ 0 then
      letI : Algebra H (K i) := ((Pi.evalRingHom K i).comp π.toRingHom).toAlgebra
      (Henselian.EtaleRootAlgebra.lift f (hroot_coord i h).choose
        (by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (hroot_coord i h).choose_spec.1)
        (isUnit_iff_ne_zero.mpr (by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (hroot_coord i h).choose_spec.2))).toRingHom.comp (RingHom.fst B H)
    else
      ((Pi.evalRingHom K i).comp π.toRingHom).comp (RingHom.snd B H)
  let vEt : B × H →+* (∀ i, K i) := Pi.ringHom vi
  have hvEt : vEt.comp uEt = π.toRingHom := by
    ext x i
    simp only [RingHom.comp_apply, Pi.ringHom_apply, vEt, uEt, RingHom.prod_apply, vi,
      Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs with h
    · letI : Algebra H (K i) := ((Pi.evalRingHom K i).comp π.toRingHom).toAlgebra
      simp only [RingHom.comp_apply]
      exact AlgHom.commutes _ x
    · rfl
  obtain ⟨s, hs1, hs2⟩ := exists_retraction_of_mem CommRingCat.etale.{u} R (∀ i, K i)
    uEt hPEt vEt hvEt
  have hs10 : s (1, 0) = e₂ := by
    obtain ⟨_, _, huniq⟩ := existsUnique_idempotent_of_subset CommRingCat.etale.{u} R K
      CommRingCat.isLocalIso_le_etale { i | π e₂ i ≠ 0 }
    have hidem1 : IsIdempotentElem (s (1, 0)) := by
      change s (1, 0) * s (1, 0) = s (1, 0); rw [← map_mul]; simp
    have hπ1 : ∀ i, (π e₂ i ≠ 0 → π (s (1, 0)) i = 1) ∧ (¬ π e₂ i ≠ 0 → π (s (1, 0)) i = 0) := by
      intro i
      have h1 : π (s (1, 0)) = vEt (1, 0) := RingHom.congr_fun hs2 (1, 0)
      constructor
      · intro hne
        rw [h1]
        simp only [vEt, Pi.ringHom_apply, vi, dif_pos hne, RingHom.comp_apply]
        exact map_one _
      · intro h0
        rw [h1]
        simp only [vEt, Pi.ringHom_apply, vi, dif_neg h0, RingHom.comp_apply, Pi.evalRingHom_apply]
        exact congrFun (map_zero π.toRingHom) i
    have hπ2 : ∀ i, (π e₂ i ≠ 0 → π e₂ i = 1) ∧ (¬ π e₂ i ≠ 0 → π e₂ i = 0) := by
      intro i
      have he_val : π e₂ i = 0 ∨ π e₂ i = 1 :=
        eq_zero_or_one_of_mul_self (by simpa [map_mul] using congrFun (congrArg π he₂_idem.eq) i)
      exact ⟨fun hne ↦ he_val.resolve_left hne, fun h0 ↦ not_not.mp h0⟩
    exact (huniq (s (1, 0)) ⟨hidem1, hπ1⟩).trans (huniq e₂ ⟨he₂_idem, hπ2⟩).symm
  let a : H := s (Henselian.EtaleRootAlgebra.root f, 0)
  have hfa : e₂ * f.eval a = 0 := by
    let sAlg : B × H →ₐ[H] H := { toRingHom := s, commutes' := fun x ↦ RingHom.congr_fun hs1 x }
    have hprod_eval : (1, (0 : H)) *
        Polynomial.aeval (Henselian.EtaleRootAlgebra.root f, (0 : H)) f = (0, 0) := by
      have hfst : Polynomial.aeval (Henselian.EtaleRootAlgebra.root f) f = 0 :=
        Henselian.EtaleRootAlgebra.aeval_root f
      ext
      · change 1 * (AlgHom.fst H B H (Polynomial.aeval _ f)) = 0
        rw [one_mul, ← Polynomial.aeval_algHom_apply]
        exact hfst
      · simp
    have h1 := congrArg sAlg hprod_eval
    rw [map_mul, show sAlg (0, 0) = 0 from map_zero sAlg, ← Polynomial.aeval_algHom_apply] at h1
    have h2 : Polynomial.aeval (sAlg (Henselian.EtaleRootAlgebra.root f, 0)) f = f.eval a := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        show f.map (algebraMap H H) = f from Polynomial.map_id]
      rfl
    rw [h2] at h1
    change s (1, 0) * f.eval a = 0 at h1
    rwa [hs10] at h1
  have hfa_mem : f.eval a ∈ m :=
    (‹m.IsMaximal›.isPrime.mem_or_mem (hfa ▸ m.zero_mem)).resolve_left he₂_not
  refine ⟨Ideal.Quotient.mk m a, ?_⟩
  rw [← hf_map, Polynomial.eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact hfa_mem

/-- `H = H_{etale}(R → ∏ K_i)` (with each `K_i` algebraically closed) is w-strictly local. -/
theorem isWStrictlyLocalRing :
    IsWStrictlyLocalRing (HenselizationAlong CommRingCat.etale.{u} R (∀ i, K i)) where
  wLocalSpace_primeSepectrum :=
    (isWLocalRing CommRingCat.etale.{u} R K
      CommRingCat.isLocalIso_le_etale).wLocalSpace_primeSepectrum
  isStrictlyHenselianLocalRing_localization m _ :=
    haveI := henselianLocalRing_localization R K m
    ⟨isSepClosed_residueField_localization R K m⟩

end ProductOfAlgClosed

section WContractibleCover

variable (R : Type u) [CommRing R]

/-- The generalized Henselization of `R` along `R → ∏_{p ∈ Spec R} κ(p)̄`:
the filtered colimit of all étale `R`-algebras mapping to the product of the algebraic closures
of all residue fields of `R`. This is a faithfully flat, ind-étale, w-contractible cover of `R`. -/
def WContractibleCover : Type u :=
  HenselizationAlong CommRingCat.etale.{u} R
    (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)

instance : CommRing (WContractibleCover R) :=
  inferInstanceAs (CommRing (HenselizationAlong CommRingCat.etale.{u} R _))

instance : Algebra R (WContractibleCover R) :=
  inferInstanceAs (Algebra R (HenselizationAlong CommRingCat.etale.{u} R _))

instance : Algebra.IndEtale R (WContractibleCover R) :=
  indEtale R (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)

instance : Module.FaithfullyFlat R (WContractibleCover R) := by
  refine faithfullyFlat_of_exists_comap CommRingCat.etale.{u} R
    (fun p : PrimeSpectrum R ↦ AlgebraicClosure p.asIdeal.ResidueField) le_rfl fun p ↦ ?_
  refine ⟨p, ?_⟩
  ext r
  simp only [RingHom.mem_ker, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply R p.asIdeal.ResidueField
    (AlgebraicClosure p.asIdeal.ResidueField),
    map_eq_zero_iff _ (algebraMap p.asIdeal.ResidueField _).injective]
  exact Ideal.algebraMap_residueField_eq_zero

instance : IsWStrictlyLocalRing (WContractibleCover R) :=
  isWStrictlyLocalRing R (fun p : PrimeSpectrum R ↦ AlgebraicClosure p.asIdeal.ResidueField)

instance :
    ExtremallyDisconnected (_root_.ConnectedComponents (PrimeSpectrum (WContractibleCover R))) :=
  extremallyDisconnected_connectedComponents CommRingCat.etale.{u} R
    (fun p : PrimeSpectrum R ↦ AlgebraicClosure p.asIdeal.ResidueField)
    CommRingCat.isLocalIso_le_etale

/-- Every faithfully flat, ind-étale algebra over `WContractibleCover R` has a retraction
(proved directly from the universal property of `HenselizationAlong`). -/
theorem WContractibleCover.exists_retraction
    (D : Type u) [CommRing D] [Algebra (WContractibleCover R) D]
    [Algebra.IndEtale (WContractibleCover R) D] [Module.FaithfullyFlat (WContractibleCover R) D] :
    ∃ f : D →+* WContractibleCover R,
      f.comp (algebraMap (WContractibleCover R) D) = RingHom.id _ := by
  letI : Algebra (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D := ‹_›
  haveI : Algebra.IndEtale (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D := ‹_›
  haveI : Module.FaithfullyFlat (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D := ‹_›
  exact exists_retraction_of_indEtale_faithfullyFlat R
    (fun p : PrimeSpectrum R ↦ AlgebraicClosure p.asIdeal.ResidueField) D

end WContractibleCover

/-! ## Section 6: Direct proof of weakly étale factorization (Stacks 097Z) -/

section WeaklyEtaleFactorization

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- **Invariance of generalized Henselization under weakly étale base change**: for any weakly
étale algebra `R → S` and any algebra `S → ∏_{i : I} K_i` into a product of algebraically closed
fields, the canonical functorial map `H_{etale}(R → ∏ K_i) → H_{etale}(S → ∏ K_i)` is
**bijective**. -/
theorem bijective_map_of_weaklyEtale [Algebra.WeaklyEtale R S]
    {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
    [Algebra R (∀ i, K i)] [Algebra S (∀ i, K i)] [IsScalarTower R S (∀ i, K i)] :
    Function.Bijective (mapRingHom CommRingCat.etale.{u} R (∀ i, K i) S) := by
  classical
  let A := ∀ i, K i
  let T_R := HenselizationAlong CommRingCat.etale.{u} R A
  let T_S := HenselizationAlong CommRingCat.etale.{u} S A
  let Φ : T_R →+* T_S := mapRingHom CommRingCat.etale.{u} R A S
  letI : Algebra T_R T_S := Φ.toAlgebra
  have hΦ_we : Algebra.WeaklyEtale T_R T_S := by
    let D := T_R ⊗[R] S
    letI : Algebra S D := Algebra.TensorProduct.rightAlgebra
    haveI : IsScalarTower R S D := .of_algebraMap_eq fun r ↦ by
      change algebraMap R T_R r ⊗ₜ[R] (1 : S) = (1 : T_R) ⊗ₜ[R] algebraMap R S r
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    haveI : Algebra.WeaklyEtale T_R D := inferInstance
    have hSD_ind : MorphismProperty.ind.{u} CommRingCat.etale.{u}
        (CommRingCat.ofHom (algebraMap S D)) := by
      have hpo : IsPushout (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap R T_R))
          (CommRingCat.ofHom (algebraMap S D))
          (CommRingCat.ofHom (algebraMap T_R D)) := by
        refine IsPushout.flip ?_
        rw [CommRingCat.isPushout_iff_isPushout]
        exact Algebra.IsPushout.of_equiv (AlgEquiv.refl : T_R ⊗[R] S ≃ₐ[T_R] T_R ⊗[R] S) rfl
      exact (inferInstance :
        (MorphismProperty.ind.{u} CommRingCat.etale.{u}).IsStableUnderCobaseChange).of_isPushout
        hpo (ind_mem CommRingCat.etale.{u} R A)
    let fD : D →ₐ[R] A :=
      Algebra.TensorProduct.lift (toBase CommRingCat.etale.{u} R A)
        ((Algebra.ofId S A).restrictScalars R) fun _ _ ↦ Commute.all _ _
    letI : Algebra D A := fD.toRingHom.toAlgebra
    haveI : IsScalarTower S D A := IsScalarTower.of_algebraMap_eq fun s ↦ by
      change algebraMap S A s = fD ((1 : T_R) ⊗ₜ[R] s)
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    have hbijSD : Function.Bijective (mapRingHom CommRingCat.etale.{u} S A D) :=
      bijective_map_of_ind CommRingCat.etale.{u} S A D hSD_ind
    let eSD : T_S ≃+* HenselizationAlong CommRingCat.etale.{u} D A :=
      RingEquiv.ofBijective _ hbijSD
    let β : D →+* T_S := eSD.symm.toRingHom.comp (algebraMap D _)
    have hβ_ind : β.IndEtale := by
      have h1 : (algebraMap D (HenselizationAlong CommRingCat.etale.{u} D A)).IndEtale :=
        (RingHom.IndEtale.algebraMap_iff D _).mpr inferInstance
      have h2 : eSD.symm.toRingHom.IndEtale := by
        letI := eSD.symm.toRingHom.toAlgebra
        haveI : Algebra.IsLocalIso _ T_S :=
          RingHom.IsLocalIso.of_bijective (f := eSD.symm.toRingHom) eSD.symm.bijective
        exact (RingHom.IndEtale.algebraMap_iff _ T_S).mpr inferInstance
      exact RingHom.IndEtale.comp h2 h1
    have hβ_we : β.WeaklyEtale := by
      algebraize [β]
      exact RingHom.weaklyEtale_algebraMap_iff.mpr
        (Algebra.IndEtale.weaklyEtale (R := D) (S := T_S))
    have hcomp_eq : β.comp (algebraMap T_R D) = Φ := by
      have hcommR : ∀ r : R,
          β (algebraMap T_R D (algebraMap R T_R r)) = Φ (algebraMap R T_R r) := by
        intro r
        have h1 : algebraMap T_R D (algebraMap R T_R r) = algebraMap S D (algebraMap R S r) :=
          (IsScalarTower.algebraMap_apply R T_R D r).symm.trans
            (IsScalarTower.algebraMap_apply R S D r)
        rw [h1, mapRingHom_algebraMap]
        apply eSD.injective
        change eSD (eSD.symm (algebraMap D _ (algebraMap S D (algebraMap R S r)))) =
          mapRingHom CommRingCat.etale.{u} S A D (algebraMap S T_S (algebraMap R S r))
        rw [eSD.apply_symm_apply, mapRingHom_algebraMap]
      letI : Algebra R T_S := Algebra.compHom T_S (algebraMap R S)
      haveI : IsScalarTower R S T_S := .of_algebraMap_eq' rfl
      have htoBase_β : ∀ d : D, toBase CommRingCat.etale.{u} S A (β d) = fD d := by
        intro d
        have h1 : toBase CommRingCat.etale.{u} D A (eSD (β d)) =
            toBase CommRingCat.etale.{u} S A (β d) :=
          toBase_map CommRingCat.etale.{u} S A D (β d)
        rw [← h1]
        change toBase CommRingCat.etale.{u} D A (eSD (eSD.symm (algebraMap D _ d))) = fD d
        rw [eSD.apply_symm_apply]
        exact (toBase CommRingCat.etale.{u} D A).commutes d
      let g₁ : T_R →ₐ[R] T_S :=
        { toRingHom := β.comp (algebraMap T_R D)
          commutes' := fun r ↦ (hcommR r).trans (mapRingHom_algebraMap _ _ _ _ r) }
      let g₂ : T_R →ₐ[R] T_S :=
        { toRingHom := Φ, commutes' := fun r ↦ mapRingHom_algebraMap _ _ _ _ r }
      obtain ⟨J, _, _, F, t, s_ι, hs_colim, hts⟩ := ind_mem CommRingCat.etale.{u} R A
      have htot : CommRingCat.ofHom g₁.toRingHom = CommRingCat.ofHom g₂.toRingHom := by
        apply hs_colim.hom_ext; intro j
        apply CommRingCat.hom_ext
        exact eq_of_toBase_comp_eq CommRingCat.etale.{u} S A (t.app j).hom (hts j).1 _ _
          (by
            ext r
            let r' : R := r
            have htsj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hts j).2) r'
            simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at htsj
            change (s_ι.app j).hom ((t.app j).hom r') = algebraMap R T_R r' at htsj
            change g₁ ((s_ι.app j).hom ((t.app j).hom r')) =
              g₂ ((s_ι.app j).hom ((t.app j).hom r'))
            rw [htsj, g₁.commutes r', g₂.commutes r'])
          (RingHom.ext fun x ↦ by
            change toBase CommRingCat.etale.{u} S A (β (algebraMap T_R D ((s_ι.app j).hom x))) =
              toBase CommRingCat.etale.{u} S A (Φ ((s_ι.app j).hom x))
            rw [htoBase_β, toBase_map]
            change fD ((s_ι.app j).hom x ⊗ₜ[R] (1 : S)) = _
            rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one])
      exact congrArg CommRingCat.Hom.hom htot
    rw [← RingHom.weaklyEtale_algebraMap_iff, RingHom.algebraMap_toAlgebra, ← hcomp_eq]
    exact RingHom.WeaklyEtale.comp (RingHom.weaklyEtale_algebraMap_iff.mpr inferInstance) hβ_we
  have hJ_preimage : (Ideal.jacobson (⊥ : Ideal T_S)).comap Φ = Ideal.jacobson (⊥ : Ideal T_R) := by
    rw [jacobson_eq_ker_toBase CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale,
      jacobson_eq_ker_toBase CommRingCat.etale.{u} S K CommRingCat.isLocalIso_le_etale]
    ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    change toBase CommRingCat.etale.{u} S A (mapRingHom CommRingCat.etale.{u} R A S x) = 0 ↔
      toBase CommRingCat.etale.{u} R A x = 0
    rw [toBase_map]
  have hidem_bij : ∀ e : T_S, IsIdempotentElem e →
      ∃! e₀ : T_R, IsIdempotentElem e₀ ∧ Φ e₀ = e := by
    intro e he
    let U : Set I := { q | toBase CommRingCat.etale.{u} S A e q = 1 }
    obtain ⟨e₀, ⟨he₀_idem, he₀_π⟩, he₀_uniq⟩ :=
      existsUnique_idempotent_of_subset CommRingCat.etale.{u} R K CommRingCat.isLocalIso_le_etale U
    obtain ⟨_, _, he_uniq⟩ :=
      existsUnique_idempotent_of_subset CommRingCat.etale.{u} S K CommRingCat.isLocalIso_le_etale U
    have he_π : ∀ q, (q ∈ U → toBase CommRingCat.etale.{u} S A e q = 1) ∧
        (q ∉ U → toBase CommRingCat.etale.{u} S A e q = 0) := by
      intro q
      have hval : toBase CommRingCat.etale.{u} S A e q = 0 ∨
          toBase CommRingCat.etale.{u} S A e q = 1 :=
        eq_zero_or_one_of_mul_self
          (by simpa [map_mul] using congrFun (congrArg (toBase CommRingCat.etale.{u} S A) he.eq) q)
      exact ⟨id, fun hne ↦ hval.resolve_right hne⟩
    refine ⟨e₀, ⟨he₀_idem, ?_⟩, ?_⟩
    · refine (he_uniq (Φ e₀) ⟨he₀_idem.map Φ, fun q ↦ ?_⟩).trans (he_uniq e ⟨he, he_π⟩).symm
      rw [toBase_map]; exact he₀_π q
    · intro e₁ ⟨he₁_idem, he₁_eq⟩
      refine he₀_uniq e₁ ⟨he₁_idem, fun q ↦ ?_⟩
      rw [← toBase_map CommRingCat.etale.{u} R A S e₁, he₁_eq]
      exact he_π q
  have hex_max : ∀ (m : Ideal T_R) [m.IsMaximal],
      ∃ (n : Ideal T_S), n.IsMaximal ∧ n.comap Φ = m := by
    intro m hm
    have hne : m.map Φ ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.map] at htop
      obtain ⟨l, hl, hsum⟩ :=
        (Finsupp.mem_span_image_iff_linearCombination T_S (v := Φ)).mp htop
      have hs_sub : ∀ a ∈ l.support, a ∈ m := fun a ha ↦ (Finsupp.mem_supported T_S _).mp hl ha
      let eOf (a : T_R) : T_R :=
        (exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} R K
          CommRingCat.isLocalIso_le_etale a).choose
      have heOf_spec (a : T_R) :=
        (exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} R K
          CommRingCat.isLocalIso_le_etale a).choose_spec
      let eProd : T_R := ∏ a ∈ l.support, (1 - eOf a)
      have heProd_not : eProd ∉ m := by
        intro hmem
        obtain ⟨a, ha_s, ha_mem⟩ := hm.isPrime.prod_mem_iff.mp hmem
        have hea : eOf a ∈ m :=
          (mem_maximal_iff_idempotent CommRingCat.etale.{u} R K
            (heOf_spec a).2.1 (heOf_spec a).2.2).mp (hs_sub a ha_s)
        exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem ha_mem hea)
          isUnit_one)
      have hΦ_jac : Φ eProd ∈ Ideal.jacobson (⊥ : Ideal T_S) := by
        have hsum' : ∑ a ∈ l.support, l a * Φ a = 1 := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hsum
        have hmul : Φ eProd = ∑ a ∈ l.support, l a * Φ (eProd * a) := by
          calc Φ eProd = Φ eProd * 1 := (mul_one _).symm
            _ = Φ eProd * ∑ a ∈ l.support, l a * Φ a := by rw [hsum']
            _ = ∑ a ∈ l.support, Φ eProd * (l a * Φ a) := by rw [Finset.mul_sum]
            _ = ∑ a ∈ l.support, l a * Φ (eProd * a) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [map_mul]; ring
        rw [hmul]
        refine Ideal.sum_mem _ fun a ha ↦ Ideal.mul_mem_left _ (l a) ?_
        have hdvd : (1 - eOf a) ∣ eProd := Finset.dvd_prod_of_mem _ ha
        obtain ⟨d, hd⟩ := hdvd
        have hJ_R : eProd * a ∈ Ideal.jacobson (⊥ : Ideal T_R) := by
          rw [hd, mul_right_comm]
          exact Ideal.mul_mem_right d _ (heOf_spec a).2.2
        rwa [← hJ_preimage, Ideal.mem_comap] at hJ_R
      have heProd_jac : eProd ∈ Ideal.jacobson (⊥ : Ideal T_R) := by
        rwa [← hJ_preimage, Ideal.mem_comap]
      exact heProd_not (mem_maximal_of_mem_jacobson_bot heProd_jac)
    obtain ⟨n, hn_max, hn_le⟩ := Ideal.exists_le_maximal (m.map Φ) hne
    refine ⟨n, hn_max, ?_⟩
    have hle : m ≤ n.comap Φ := Ideal.map_le_iff_le_comap.mp hn_le
    exact (hm.eq_of_le (hn_max.isPrime.comap Φ).ne_top hle).symm
  haveI (m : Ideal T_R) [m.IsMaximal] : (hex_max m).choose.IsPrime :=
    (hex_max m).choose_spec.1.isPrime
  let g_loc (m : Ideal T_R) [m.IsMaximal] :
      T_S →ₗ[T_R] Localization.AtPrime (hex_max m).choose :=
    (IsScalarTower.toAlgHom T_R T_S (Localization.AtPrime (hex_max m).choose)).toLinearMap
  have hloc_n : ∀ (m : Ideal T_R) [m.IsMaximal],
      IsLocalizedModule m.primeCompl (g_loc m) := by
    intro m hm
    let n : Ideal T_S := (hex_max m).choose
    haveI hn_max : n.IsMaximal := (hex_max m).choose_spec.1
    have hn_comap : n.comap Φ = m := (hex_max m).choose_spec.2
    refine IsLocalizedModule.mk ?_ ?_ ?_
    · rintro ⟨s, hs⟩
      have hΦs : Φ s ∈ n.primeCompl := by
        change Φ s ∉ n
        rwa [← Ideal.mem_comap, hn_comap]
      have hunit : IsUnit (algebraMap T_R (Localization.AtPrime n) s) := by
        rw [IsScalarTower.algebraMap_apply T_R T_S (Localization.AtPrime n)]
        exact IsLocalization.map_units _ ⟨Φ s, hΦs⟩
      convert hunit.map (Algebra.lmul T_R (Localization.AtPrime n)).toRingHom
      ext x
      dsimp only [n]
      rw [Module.algebraMap_end_apply, Algebra.smul_def]
      rfl
    · intro z
      obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective n.primeCompl z
      obtain ⟨e, he_idem, he_span, hker⟩ :=
        exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} S K
          CommRingCat.isLocalIso_le_etale t
      have he_not : e ∉ n :=
        mt (mem_maximal_iff_idempotent CommRingCat.etale.{u} S K he_span hker).mpr ht
      obtain ⟨s, ⟨-, hΦs⟩, -⟩ := hidem_bij e he_idem
      have hs_not : s ∉ m := by
        rw [← hn_comap, Ideal.mem_comap, hΦs]; exact he_not
      rw [Ideal.mem_span_singleton] at he_span
      obtain ⟨c, hct⟩ := he_span
      refine ⟨⟨b * c, ⟨s, hs_not⟩⟩, ?_⟩
      change s • IsLocalization.mk' (Localization.AtPrime n) b ⟨t, ht⟩ =
        algebraMap T_S (Localization.AtPrime n) (b * c)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply T_R T_S (Localization.AtPrime n),
        show algebraMap T_R T_S s = Φ s from rfl, hΦs, hct, map_mul,
        mul_comm (algebraMap T_S (Localization.AtPrime n) t), mul_assoc,
        show algebraMap T_S (Localization.AtPrime n) t =
          algebraMap T_S (Localization.AtPrime n) (⟨t, ht⟩ : n.primeCompl) from rfl,
        IsLocalization.mk'_spec', ← map_mul, mul_comm]
    · intro x y hxy
      change algebraMap T_S (Localization.AtPrime n) x =
        algebraMap T_S (Localization.AtPrime n) y at hxy
      rw [IsLocalization.eq_iff_exists n.primeCompl] at hxy
      obtain ⟨⟨t, ht⟩, htxy⟩ := hxy
      obtain ⟨e, he_idem, he_span, hker⟩ :=
        exists_idempotent_mul_mem_jacobson CommRingCat.etale.{u} S K
          CommRingCat.isLocalIso_le_etale t
      have he_not : e ∉ n :=
        mt (mem_maximal_iff_idempotent CommRingCat.etale.{u} S K he_span hker).mpr ht
      obtain ⟨s, ⟨-, hΦs⟩, -⟩ := hidem_bij e he_idem
      have hs_not : s ∉ m := by
        rw [← hn_comap, Ideal.mem_comap, hΦs]; exact he_not
      rw [Ideal.mem_span_singleton] at he_span
      obtain ⟨c, hct⟩ := he_span
      refine ⟨⟨s, hs_not⟩, ?_⟩
      change Φ s * x = Φ s * y
      rw [hΦs, hct, mul_comm t c, mul_assoc, mul_assoc, htxy]
  haveI : ∀ (m : Ideal T_R) [m.IsMaximal], IsLocalizedModule.AtPrime m (g_loc m) :=
    fun m _ ↦ hloc_n m
  have hbij_loc : ∀ (m : Ideal T_R) [m.IsMaximal],
      Function.Bijective
        (IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap T_R (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap T_R T_S)) := by
    intro m hm
    let n : Ideal T_S := (hex_max m).choose
    haveI hn_max : n.IsMaximal := (hex_max m).choose_spec.1
    have hn_comap : n.comap Φ = m := (hex_max m).choose_spec.2
    haveI : IsWStrictlyLocalRing T_R := isWStrictlyLocalRing R K
    have hbij_olivier_aux :
        ∀ (m' : Ideal T_R) [m'.IsMaximal] (hm' : n.comap Φ = m'),
          Function.Bijective (Localization.localRingHom m' n Φ hm'.symm) := by
      rintro m' hm' rfl
      haveI : IsStrictlyHenselianLocalRing (Localization.AtPrime (n.comap (algebraMap T_R T_S))) :=
        IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization _
      exact Algebra.WeaklyEtale.bijective_localRingHom_of_isStrictlyHenselianLocalRing n
    have hbij_olivier :
        Function.Bijective (Localization.localRingHom m n Φ hn_comap.symm) :=
      hbij_olivier_aux m hn_comap
    have hmap_eq :
        (IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap T_R (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap T_R T_S) : Localization.AtPrime m → Localization.AtPrime n) =
        Localization.localRingHom m n Φ hn_comap.symm := by
      let f1 : Localization.AtPrime m →ₗ[T_R] Localization.AtPrime n :=
        IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap T_R (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap T_R T_S)
      let f2 : Localization.AtPrime m →ₗ[T_R] Localization.AtPrime n :=
        { toFun := Localization.localRingHom m n Φ hn_comap.symm
          map_add' := map_add _
          map_smul' := fun r x ↦ by
            simp only [Algebra.smul_def, RingHom.id_apply, map_mul]
            congr 1
            exact Localization.localRingHom_to_map m n Φ hn_comap.symm r }
      suffices hlin : f1 = f2 from congrArg DFunLike.coe hlin
      refine IsLocalizedModule.ext m.primeCompl
        (Algebra.linearMap T_R (Localization.AtPrime m))
        (IsLocalizedModule.map_units (g_loc m)) ?_
      refine LinearMap.ext fun r ↦ ?_
      change f1 (algebraMap T_R (Localization.AtPrime m) r) =
        Localization.localRingHom m n Φ hn_comap.symm (algebraMap T_R (Localization.AtPrime m) r)
      rw [Localization.localRingHom_to_map]
      exact IsLocalizedModule.map_apply m.primeCompl
        (Algebra.linearMap T_R (Localization.AtPrime m))
        (g_loc m)
        (Algebra.linearMap T_R T_S) r
    rw [hmap_eq]
    exact hbij_olivier
  exact @bijective_of_isLocalized_maximal T_R T_R T_S _ _ _ _ _
    (fun m _ ↦ Localization.AtPrime m) _ _
    (fun m _ ↦ Algebra.linearMap T_R (Localization.AtPrime m)) _
    (fun m _ ↦ Localization.AtPrime (hex_max m).choose) _ _
    g_loc (fun m _ ↦ hloc_n m)
    (Algebra.linearMap T_R T_S)
    hbij_loc

/-- **Stacks 097Z** (direct proof via `HenselizationAlong`): if `S` is a weakly étale `R`-algebra,
there exists a faithfully flat, ind-étale `S`-algebra `T` that is ind-étale over `R`. -/
theorem exists_indEtale_of_weaklyEtale [Algebra.WeaklyEtale R S] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra S T) (_ : IsScalarTower R S T),
      Algebra.IndEtale S T ∧ Module.FaithfullyFlat S T ∧ Algebra.IndEtale R T := by
  letI (q : PrimeSpectrum S) : Algebra R q.asIdeal.ResidueField :=
    Algebra.compHom q.asIdeal.ResidueField (algebraMap R S)
  haveI (q : PrimeSpectrum S) : IsScalarTower R S q.asIdeal.ResidueField :=
    .of_algebraMap_eq' rfl
  let A := ∀ q : PrimeSpectrum S, AlgebraicClosure q.asIdeal.ResidueField
  let T := WContractibleCover S
  letI : Algebra R T := Algebra.compHom T (algebraMap R S)
  haveI : IsScalarTower R S T := .of_algebraMap_eq' rfl
  have hbij := bijective_map_of_weaklyEtale R S
    (fun q : PrimeSpectrum S ↦ AlgebraicClosure q.asIdeal.ResidueField)
  let e : HenselizationAlong CommRingCat.etale.{u} R A ≃ₐ[R] T :=
    AlgEquiv.ofBijective
      { toRingHom := mapRingHom CommRingCat.etale.{u} R A S
        commutes' := fun r ↦ mapRingHom_algebraMap CommRingCat.etale.{u} R A S r } hbij
  haveI : Algebra.IndEtale R T := by
    rw [← RingHom.IndEtale.algebraMap_iff]
    have h1 : (algebraMap R (HenselizationAlong CommRingCat.etale.{u} R A)).IndEtale :=
      (RingHom.IndEtale.algebraMap_iff R _).mpr inferInstance
    have h2 : e.toRingHom.IndEtale := by
      letI := e.toRingHom.toAlgebra
      haveI : Algebra.IsLocalIso _ T :=
        RingHom.IsLocalIso.of_bijective (f := e.toRingHom) e.bijective
      exact (RingHom.IndEtale.algebraMap_iff _ T).mpr inferInstance
    have hcomp : e.toRingHom.comp (algebraMap R (HenselizationAlong CommRingCat.etale.{u} R A)) =
        algebraMap R T := by
      ext r; exact e.commutes r
    rw [← hcomp]
    exact RingHom.IndEtale.comp h2 h1
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end WeaklyEtaleFactorization

end HenselizationAlong
