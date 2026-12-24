/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Proetale.Algebra.Etale
import Proetale.Algebra.IndEtale
import Proetale.Algebra.IndWeaklyEtale
import Proetale.Algebra.IndZariski
import Proetale.Algebra.WLocal
import Proetale.Mathlib.CategoryTheory.MorphismProperty.Henselization
import Proetale.Mathlib.RingTheory.Etale.Prod
import Proetale.Mathlib.RingTheory.Henselian

/-!
# `P`-Henselian ring homomorphisms and generalized Henselization along a ring homomorphism

Given a morphism property `P` of `CommRingCat` satisfying `HenselizationAlong.GoodProperty P`
(contains identities, closed under composition, pushouts, and codiagonals, pre-ind-spreads,
and essentially small under any ring `R` — in particular `P = CommRingCat.etale` or
`P = CommRingCat.isLocalIso`), we develop the general theory of **`P`-Henselian ring
homomorphisms** and the **generalized `P`-Henselization along a ring homomorphism**.

## Main definitions and results

- **`P`-Henselian ring homomorphisms (Section 1)**:
  - `RingHom.IsHenselianAlong P f`: right lifting property for retractions of `P`-maps over `f`.
    Specializes to `RingHom.IsHenselian` (`P = CommRingCat.etale`) and `RingHom.IsZariskian`
    (`P = CommRingCat.isLocalIso`).
  - Closure under isomorphisms, composition (`comp`), and right cancellation (`of_comp`).
  - Automatic uniqueness and full orthogonal lifting against `P` (`existsUnique_lift_of_mem`)
    and `Ind-P` (`existsUnique_lift_of_ind`), making `(Ind-P, IsHenselianAlong P)` an
    orthogonal factorization system on `CommRingCat`.
  - For any `P ≥ isLocalIso`, `ker f ≤ Ideal.jacobson ⊥` (`ker_le_jacobson`).
  - For any Henselian homomorphism `f : R →+* A`, `(R, ker f)` is a Henselian pair
    (`RingHom.IsHenselian.henselianRing_ker`).

- **Generalized `P`-Henselization and universal property (Section 2)**:
  - `HenselizationAlong P R A := colim_{(B, B →_R A), R → B ∈ P} B` is `Ind-P` over `R`
    (`ind_mem`, `indEtale`, `indZariski`).
  - Its canonical map `toBase : HenselizationAlong P R A →ₐ[R] A` is **`P`-Henselian**
    (`isHenselianAlong_toBase`, `isHenselian_toBase`, `isZariskian_toBase`).
  - **Universal property** (`existsUnique_lift`, `lift`, `liftEquiv`): `(H_P(R → A), toBase)` is
    initial among all factorizations `R → S → A` with `S → A` `P`-Henselian.
  - **Characterization** (`isHenselianAlong_iff_bijective_algebraMap`): `R → A` is `P`-Henselian
    iff `R → H_P(R → A)` is bijective.
  - Functoriality (`mapRingHom`) and invariance under `Ind-P` base change (`bijective_map_of_ind`).

- **Zariskian maps into a product of fields (Section 3)** & **Ind-Zariski cover (Section 4)**:
  - For any Zariskian homomorphism `f : H →+* ∏_{i : I} K_i` into a product of fields:
    `jacobson ⊥ = ker f`, unique idempotent lifting `Idem(H) ≃ Set I`, surjective localizations
    `H → Hₘ`, `IsWLocalRing H`, and `ExtremallyDisconnected (ConnectedComponents (Spec H))`.
  - Specializes to `ZariskizationCover R := H_{isLocalIso}(R → ∏_{p} κ(p))`.

- **Henselian maps into a product of fields (Section 5)** & **W-contractible cover**:
  - For any Henselian homomorphism `f : H →+* ∏_{i : I} K_i` into a product of fields,
    `(H, jacobson ⊥)` is a Henselian pair and every localization `Hₘ` is a Henselian local ring.
  - When each `K_i` is algebraically closed, every faithfully flat ind-étale `H`-algebra splits
    (`RingHom.IsHenselian.exists_retraction_of_indEtale_faithfullyFlat`) and `H` is w-strictly
    local (`RingHom.IsHenselian.isWStrictlyLocalRing`).
  - Specializes to `WContractibleCover R := H_{etale}(R → ∏_{p} κ(p)̄)`.

- **Weakly étale rigidity & direct proof of Stacks 097Z (Section 6)**:
  - `RingHom.IsHenselian.bijective_of_weaklyEtale`: any weakly étale map `Φ : H₁ →+* H₂`
    between Henselian homomorphisms into a product of algebraically closed fields is bijective.
  - `HenselizationAlong.bijective_map_of_weaklyEtale` & `exists_indEtale_of_weaklyEtale`
    (direct proof of Stacks 097Z).

- **Special cases — local rings, Henselian local rings, and Henselian pairs (Section 7)**:
  - `IsLocalRing.isZariskian_residue`: every local ring is Zariskian along its residue map.
  - `HenselianLocalRing.iff_isHenselian_residue`: a local ring `R` is Henselian iff
    `IsLocalRing.residue R` is Henselian.
  - `IsStrictlyHenselianLocalRing.iff_isHenselian_algebraicClosure`: a local ring `R` is strictly
    Henselian iff `algebraMap R (AlgebraicClosure (IsLocalRing.ResidueField R))` is Henselian.
  - `RingHom.IsHenselian.existsUnique_monic_mul_of_map_eq_mul`: Henselian homomorphisms lift
    coprime factorizations of monic polynomials uniquely.
  - `HenselianRing.exists_retraction_of_standardEtale`: Henselian pairs lift all standard étale
    sections (and conversely `(Ideal.Quotient.mk I).IsHenselian → HenselianRing R I` in Section 1).

- **Categorical bridge — Kan extensions and orthogonal factorization systems (Section 8)**:
  - Connects `RingHom.IsHenselianAlong P` and `HenselizationAlong P R A` to the general
    categorical construction in `Proetale.Mathlib.CategoryTheory.MorphismProperty.Henselization`:
    `RingHom.isHenselianAlong_iff_rlp`, `HenselizationAlong.isoHenselizationObj`, and
    `MorphismProperty.IsWeakFactorizationSystem` instances for `(ind-étale, Henselian)` and
    `(ind-Zariski, Zariskian)` on `CommRingCat`.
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

/-! ## Section 1: `P`-Henselian ring homomorphisms -/

namespace HenselizationAlong

/-- Hypotheses on a morphism property `P` of `CommRingCat` ensuring that
`(Ind-P, IsHenselianAlong P)` forms an orthogonal factorization system on `CommRingCat`, with
factorization given by the filtered colimit `HenselizationAlong P R A`. -/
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

end HenselizationAlong

/-- A ring homomorphism `f : R →+* A` is **`P`-Henselian** if every `P`-morphism `u : R →+* C`
equipped with a factorization `v : C →+* A` of `f` admits a retraction `s : C →+* R` over `A`.
When `HenselizationAlong.GoodProperty P` holds, this is equivalent to unique right lifting
against `P`, unique right lifting against `Ind-P`, and bijectivity of `R → H_P(R → A)`. -/
def RingHom.IsHenselianAlong (P : MorphismProperty CommRingCat.{u})
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) : Prop :=
  ∀ ⦃C : Type u⦄ [CommRing C] (u : R →+* C), P (CommRingCat.ofHom u) →
    ∀ (v : C →+* A), v.comp u = f →
      ∃ s : C →+* R, s.comp u = RingHom.id R ∧ f.comp s = v

/-- A ring homomorphism `f : R →+* A` is **Henselian** if it is `etale`-Henselian
(has the right lifting property against étale ring homomorphisms). -/
abbrev RingHom.IsHenselian {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) : Prop :=
  f.IsHenselianAlong CommRingCat.etale.{u}

/-- A ring homomorphism `f : R →+* A` is **Zariskian** if it is `isLocalIso`-Henselian
(has the right lifting property against local isomorphisms). -/
abbrev RingHom.IsZariskian {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) : Prop :=
  f.IsHenselianAlong CommRingCat.isLocalIso.{u}

namespace RingHom.IsHenselianAlong

variable {P P₁ P₂ : MorphismProperty CommRingCat.{u}}

/-- Antitonicity in the morphism property `P`: if `P₁ ≤ P₂` and `f` is `P₂`-Henselian, then
`f` is `P₁`-Henselian. -/
lemma mono (hP : P₁ ≤ P₂) {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.IsHenselianAlong P₂) : f.IsHenselianAlong P₁ :=
  fun _ _ u hu v hv ↦ hf u (hP _ hu) v hv

/-- Every Henselian ring homomorphism is Zariskian. -/
lemma _root_.RingHom.IsHenselian.isZariskian {R A : Type u} [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselian) : f.IsZariskian :=
  hf.mono CommRingCat.isLocalIso_le_etale

/-- Every bijective ring homomorphism is `P`-Henselian for any `P`. -/
lemma of_bijective {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : Function.Bijective f) : f.IsHenselianAlong P := by
  let e : R ≃+* A := RingEquiv.ofBijective f hf
  intro C _ u _ v hv
  refine ⟨e.symm.toRingHom.comp v, ?_, ?_⟩
  · ext r
    change e.symm (v (u r)) = r
    rw [← RingHom.comp_apply, hv]
    exact e.symm_apply_apply r
  · ext c
    change e (e.symm (v c)) = v c
    exact e.apply_symm_apply (v c)

/-- The identity ring homomorphism is `P`-Henselian for any `P`. -/
lemma id (R : Type u) [CommRing R] : (RingHom.id R).IsHenselianAlong P :=
  of_bijective Function.bijective_id

/-- Precomposing a `P`-Henselian ring homomorphism with a ring isomorphism preserves
`P`-Henselianity. -/
lemma of_comp_ringEquiv [HenselizationAlong.GoodProperty P]
    {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A]
    (e : R ≃+* R') {f : R' →+* A} (hf : f.IsHenselianAlong P) :
    (f.comp e.toRingHom).IsHenselianAlong P := by
  intro C _ u hu v hv
  have hu' : P (CommRingCat.ofHom (u.comp e.symm.toRingHom)) := by
    have hcomp : CommRingCat.ofHom (u.comp e.symm.toRingHom) =
        (CommRingCat.ofHom e.symm.toRingHom) ≫ CommRingCat.ofHom u := rfl
    rw [hcomp]
    haveI : IsIso (CommRingCat.ofHom e.symm.toRingHom) :=
      (RingEquiv.toCommRingCatIso e.symm).isIso_hom
    exact P.comp_mem _ _ (P.of_isIso _) hu
  have hv' : v.comp (u.comp e.symm.toRingHom) = f := by
    ext x
    change (v.comp u) (e.symm x) = f x
    rw [hv]
    simp
  obtain ⟨s, hs1, hs2⟩ := hf (u.comp e.symm.toRingHom) hu' v hv'
  refine ⟨e.symm.toRingHom.comp s, ?_, ?_⟩
  · ext r
    change e.symm (s (u r)) = r
    have h1 := RingHom.congr_fun hs1 (e r)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply, RingHom.id_apply] at h1
    rw [h1, RingEquiv.symm_apply_apply]
  · ext c
    change f (e (e.symm (s c))) = v c
    rw [RingEquiv.apply_symm_apply]
    exact RingHom.congr_fun hs2 c

/-- Postcomposing a `P`-Henselian ring homomorphism with a ring isomorphism preserves
`P`-Henselianity. -/
lemma of_ringEquiv_comp {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A']
    (e : A ≃+* A') {f : R →+* A} (hf : f.IsHenselianAlong P) :
    (e.toRingHom.comp f).IsHenselianAlong P := by
  intro C _ u hu v hv
  have hv' : (e.symm.toRingHom.comp v).comp u = f := by
    ext r
    change e.symm ((v.comp u) r) = f r
    rw [hv]
    exact e.symm_apply_apply (f r)
  obtain ⟨s, hs1, hs2⟩ := hf u hu (e.symm.toRingHom.comp v) hv'
  refine ⟨s, hs1, ?_⟩
  ext c
  change e (f (s c)) = v c
  rw [← RingHom.comp_apply, hs2]
  exact e.apply_symm_apply (v c)

/-- **Uniqueness of lifts over `A`**: if `f : R →+* A` is `P`-Henselian, `g : B →+* C` lies in
`P`, and `s₁, s₂ : C →+* R` agree on `B` and after composing with `f`, then `s₁ = s₂`. -/
theorem eq_of_comp_eq [HenselizationAlong.GoodProperty P]
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (g : B →+* C) (hg : P (CommRingCat.ofHom g))
    (s₁ s₂ : C →+* R) (hB : s₁.comp g = s₂.comp g) (hA : f.comp s₁ = f.comp s₂) :
    s₁ = s₂ := by
  set gC := CommRingCat.ofHom g
  set s₁C := CommRingCat.ofHom s₁
  set s₂C := CommRingCat.ofHom s₂
  have hBC : gC ≫ s₁C = gC ≫ s₂C := CommRingCat.hom_ext hB
  let Δ : pushout gC gC ⟶ CommRingCat.of C := pushout.desc (𝟙 _) (𝟙 _) rfl
  have hΔ : P Δ := HenselizationAlong.GoodProperty.codiag_mem gC hg
  let s₁₂ : pushout gC gC ⟶ CommRingCat.of R := pushout.desc s₁C s₂C hBC
  let q : CommRingCat.of R ⟶ pushout Δ s₁₂ := pushout.inr Δ s₁₂
  have hq : P q := P.pushout_inr Δ s₁₂ hΔ
  have hqeq : s₁C ≫ q = s₂C ≫ q := by
    have h1 : pushout.inl gC gC ≫ s₁₂ ≫ q = s₁C ≫ q := by rw [pushout.inl_desc_assoc]
    have h2 : pushout.inr gC gC ≫ s₁₂ ≫ q = s₂C ≫ q := by rw [pushout.inr_desc_assoc]
    rw [← h1, ← h2, pushout.condition.symm, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
  let fC := CommRingCat.ofHom f
  have hAC : s₁C ≫ fC = s₂C ≫ fC := CommRingCat.hom_ext hA
  have hΔf : Δ ≫ s₁C ≫ fC = s₁₂ ≫ fC := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, Category.id_comp, pushout.inl_desc_assoc]
    · rw [pushout.inr_desc_assoc, Category.id_comp, pushout.inr_desc_assoc, hAC]
  let vC : pushout Δ s₁₂ ⟶ CommRingCat.of A := pushout.desc (s₁C ≫ fC) fC hΔf
  have hvC : vC.hom.comp q.hom = f :=
    congrArg CommRingCat.Hom.hom (pushout.inr_desc (s₁C ≫ fC) fC hΔf)
  obtain ⟨r, hr, -⟩ := hf q.hom hq vC.hom hvC
  ext c
  have hq_c : q.hom (s₁ c) = q.hom (s₂ c) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hqeq) c
  calc s₁ c = r (q.hom (s₁ c)) := (RingHom.congr_fun hr (s₁ c)).symm
    _ = r (q.hom (s₂ c)) := by rw [hq_c]
    _ = s₂ c := RingHom.congr_fun hr (s₂ c)

/-- **Unique right lifting property against `P`**: if `f : R →+* A` is `P`-Henselian and
`u : R₀ →+* B` is in `P`, then every commutative square `v ∘ u = f ∘ φ` admits a unique
diagonal filler `g : B →+* R`. -/
theorem existsUnique_lift_of_mem [HenselizationAlong.GoodProperty P]
    {R₀ B R A : Type u} [CommRing R₀] [CommRing B] [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R₀ →+* B) (hu : P (CommRingCat.ofHom u))
    (φ : R₀ →+* R) (v : B →+* A) (hsq : v.comp u = f.comp φ) :
    ∃! g : B →+* R, g.comp u = φ ∧ f.comp g = v := by
  let uC := CommRingCat.ofHom u
  let φC := CommRingCat.ofHom φ
  let Q : CommRingCat.{u} := pushout uC φC
  have hQ : P (pushout.inr uC φC) := P.pushout_inr uC φC hu
  have hsqC : uC ≫ CommRingCat.ofHom v = φC ≫ CommRingCat.ofHom f := CommRingCat.hom_ext hsq
  let vQ : Q ⟶ CommRingCat.of A :=
    pushout.desc (CommRingCat.ofHom v) (CommRingCat.ofHom f) hsqC
  have hvQ : vQ.hom.comp (pushout.inr uC φC).hom = f :=
    congrArg CommRingCat.Hom.hom
      (pushout.inr_desc (CommRingCat.ofHom v) (CommRingCat.ofHom f) hsqC)
  have hvQl : vQ.hom.comp (pushout.inl uC φC).hom = v :=
    congrArg CommRingCat.Hom.hom
      (pushout.inl_desc (CommRingCat.ofHom v) (CommRingCat.ofHom f) hsqC)
  obtain ⟨s, hs1, hs2⟩ := hf (pushout.inr uC φC).hom hQ vQ.hom hvQ
  refine ⟨s.comp (pushout.inl uC φC).hom, ⟨?_, ?_⟩, ?_⟩
  · ext r₀
    have hcond : (pushout.inl uC φC).hom (u r₀) = (pushout.inr uC φC).hom (φ r₀) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (pushout.condition (f := uC) (g := φC))) r₀
    change s ((pushout.inl uC φC).hom (u r₀)) = φ r₀
    rw [hcond]
    exact RingHom.congr_fun hs1 (φ r₀)
  · ext b
    change f (s ((pushout.inl uC φC).hom b)) = v b
    rw [← RingHom.comp_apply, hs2]
    exact RingHom.congr_fun hvQl b
  · intro g' ⟨hg'1, hg'2⟩
    refine hf.eq_of_comp_eq u hu g' (s.comp (pushout.inl uC φC).hom) ?_ ?_
    · rw [hg'1]
      ext r₀
      have hcond : (pushout.inl uC φC).hom (u r₀) = (pushout.inr uC φC).hom (φ r₀) :=
        DFunLike.congr_fun
          (congrArg CommRingCat.Hom.hom (pushout.condition (f := uC) (g := φC))) r₀
      change φ r₀ = s ((pushout.inl uC φC).hom (u r₀))
      rw [hcond]
      exact (RingHom.congr_fun hs1 (φ r₀)).symm
    · rw [hg'2]
      ext b
      change v b = f (s ((pushout.inl uC φC).hom b))
      rw [← RingHom.comp_apply, hs2]
      exact (RingHom.congr_fun hvQl b).symm

/-- Unique retraction for `P`-maps over a `P`-Henselian ring homomorphism `f : R →+* A`. -/
theorem existsUnique_retraction_of_mem [HenselizationAlong.GoodProperty P]
    {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R →+* C) (hu : P (CommRingCat.ofHom u))
    (v : C →+* A) (hv : v.comp u = f) :
    ∃! s : C →+* R, s.comp u = RingHom.id R ∧ f.comp s = v :=
  hf.existsUnique_lift_of_mem u hu (RingHom.id R) v (by simpa using hv)

/-- **Composition**: the composite of two `P`-Henselian ring homomorphisms is `P`-Henselian. -/
theorem comp [HenselizationAlong.GoodProperty P]
    {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    {f : R →+* S} {g : S →+* A} (hg : g.IsHenselianAlong P) (hf : f.IsHenselianAlong P) :
    (g.comp f).IsHenselianAlong P := by
  intro C _ u hu v hv
  obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hg.existsUnique_lift_of_mem u hu f v hv
  obtain ⟨s, hs1, hs2⟩ := hf u hu w hw1
  refine ⟨s, hs1, ?_⟩
  rw [RingHom.comp_assoc, hs2, hw2]

/-- **Right cancellation**: if `g ∘ f` and `g` are `P`-Henselian, then `f` is `P`-Henselian. -/
theorem of_comp [HenselizationAlong.GoodProperty P]
    {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    {f : R →+* S} {g : S →+* A} (hgf : (g.comp f).IsHenselianAlong P) (hg : g.IsHenselianAlong P) :
    f.IsHenselianAlong P := by
  intro C _ u hu v hv
  have hvg : (g.comp v).comp u = g.comp f := by rw [RingHom.comp_assoc, hv]
  obtain ⟨s, hs1, hs2⟩ := hgf u hu (g.comp v) hvg
  refine ⟨s, hs1, ?_⟩
  refine hg.eq_of_comp_eq u hu (f.comp s) v ?_ ?_
  · rw [RingHom.comp_assoc, hs1, RingHom.comp_id, hv]
  · rw [← RingHom.comp_assoc, hs2]

/-- **Uniqueness of lifts from `Ind-P`-maps**: if `f : R →+* A` is `P`-Henselian,
`u : R₀ →+* D` lies in `Ind-P`, and `g₁, g₂ : D →+* R` agree on `R₀` and after composing with
`f`, then `g₁ = g₂`. -/
theorem eq_of_comp_ind_eq [HenselizationAlong.GoodProperty P]
    {R₀ D R A : Type u} [CommRing R₀] [CommRing D] [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R₀ →+* D) (hu : MorphismProperty.ind.{u} P (CommRingCat.ofHom u))
    (g₁ g₂ : D →+* R) (hR₀ : g₁.comp u = g₂.comp u) (hA : f.comp g₁ = f.comp g₂) :
    g₁ = g₂ := by
  obtain ⟨J, _, _, F, t, s_ι, hs_colim, hts⟩ := hu
  have htot : CommRingCat.ofHom g₁ = CommRingCat.ofHom g₂ := by
    apply hs_colim.hom_ext; intro j
    apply CommRingCat.hom_ext
    refine hf.eq_of_comp_eq (t.app j).hom (hts j).1
      (g₁.comp (s_ι.app j).hom) (g₂.comp (s_ι.app j).hom) ?_ ?_
    · have htj : (s_ι.app j).hom.comp (t.app j).hom = u :=
        congrArg CommRingCat.Hom.hom (hts j).2
      rw [RingHom.comp_assoc, htj, RingHom.comp_assoc, htj, hR₀]
    · rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, hA]
  exact congrArg CommRingCat.Hom.hom htot

/-- **Unique right lifting property against `Ind-P`**: if `f : R →+* A` is `P`-Henselian and
`u : R₀ →+* D` lies in `Ind-P`, then every commutative square `v ∘ u = f ∘ φ` admits a unique
diagonal filler `g : D →+* R`. -/
theorem existsUnique_lift_of_ind [HenselizationAlong.GoodProperty P]
    {R₀ D R A : Type u} [CommRing R₀] [CommRing D] [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R₀ →+* D) (hu : MorphismProperty.ind.{u} P (CommRingCat.ofHom u))
    (φ : R₀ →+* R) (v : D →+* A) (hsq : v.comp u = f.comp φ) :
    ∃! g : D →+* R, g.comp u = φ ∧ f.comp g = v := by
  obtain ⟨J, _, _, F, t, s_ι, hs_colim, hts⟩ := hu
  have hstep : ∀ j : J, ∃! gj : F.obj j →+* R,
      gj.comp (t.app j).hom = φ ∧ f.comp gj = v.comp (s_ι.app j).hom := by
    intro j
    refine hf.existsUnique_lift_of_mem (t.app j).hom (hts j).1 φ (v.comp (s_ι.app j).hom) ?_
    have htj : (s_ι.app j).hom.comp (t.app j).hom = u :=
      congrArg CommRingCat.Hom.hom (hts j).2
    rw [RingHom.comp_assoc, htj, hsq]
  let gStage (j : J) : F.obj j ⟶ CommRingCat.of R :=
    CommRingCat.ofHom (hstep j).choose
  have hgStage_nat : ∀ {j₁ j₂ : J} (α : j₁ ⟶ j₂), F.map α ≫ gStage j₂ = gStage j₁ := by
    intro j₁ j₂ α
    apply CommRingCat.hom_ext
    refine (hstep j₁).choose_spec.2 ((gStage j₂).hom.comp (F.map α).hom) ⟨?_, ?_⟩
    · have ht_nat : (F.map α).hom.comp (t.app j₁).hom = (t.app j₂).hom := by
        have h := t.naturality α
        simp only [Functor.const_obj_map] at h
        exact congrArg CommRingCat.Hom.hom h.symm
      rw [RingHom.comp_assoc, ht_nat]
      exact (hstep j₂).choose_spec.1.1
    · have hs_nat : (s_ι.app j₂).hom.comp (F.map α).hom = (s_ι.app j₁).hom := by
        have h := s_ι.naturality α
        simp only [Functor.const_obj_map] at h
        exact congrArg CommRingCat.Hom.hom h
      change f.comp ((hstep j₂).choose.comp (F.map α).hom) = v.comp (s_ι.app j₁).hom
      rw [← RingHom.comp_assoc, (hstep j₂).choose_spec.1.2, RingHom.comp_assoc, hs_nat]
  let gCocone : Cocone F :=
    { pt := CommRingCat.of R
      ι := { app := gStage, naturality := fun _ _ α ↦ by simpa using hgStage_nat α } }
  let gCat : CommRingCat.of D ⟶ CommRingCat.of R := hs_colim.desc gCocone
  have hg_comp : gCat.hom.comp u = φ := by
    obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
    have htj : (s_ι.app j₀).hom.comp (t.app j₀).hom = u :=
      congrArg CommRingCat.Hom.hom (hts j₀).2
    have hfac : gCat.hom.comp (s_ι.app j₀).hom = (gStage j₀).hom :=
      congrArg CommRingCat.Hom.hom (hs_colim.fac gCocone j₀)
    rw [← htj, ← RingHom.comp_assoc, hfac]
    exact (hstep j₀).choose_spec.1.1
  have hfg : f.comp gCat.hom = v := by
    have htot : gCat ≫ CommRingCat.ofHom f = CommRingCat.ofHom v := by
      apply hs_colim.hom_ext; intro j
      have hfac : s_ι.app j ≫ gCat = gStage j := hs_colim.fac gCocone j
      rw [← Category.assoc, hfac]
      exact CommRingCat.hom_ext (hstep j).choose_spec.1.2
    exact congrArg CommRingCat.Hom.hom htot
  refine ⟨gCat.hom, ⟨hg_comp, hfg⟩, fun g' ⟨hg'1, hg'2⟩ ↦ ?_⟩
  exact hf.eq_of_comp_ind_eq u ⟨J, ‹_›, ‹_›, F, t, s_ι, hs_colim, hts⟩ g' gCat.hom
    (hg'1.trans hg_comp.symm) (hg'2.trans hfg.symm)

/-- Unique retraction for `Ind-P`-maps over a `P`-Henselian ring homomorphism `f : R →+* A`. -/
theorem existsUnique_retraction_of_ind [HenselizationAlong.GoodProperty P]
    {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R →+* D) (hu : MorphismProperty.ind.{u} P (CommRingCat.ofHom u))
    (v : D →+* A) (hv : v.comp u = f) :
    ∃! s : D →+* R, s.comp u = RingHom.id R ∧ f.comp s = v :=
  hf.existsUnique_lift_of_ind u hu (RingHom.id R) v (by simpa using hv)

/-- For any `P`-Henselian ring homomorphism `f : R →+* A` with `isLocalIso ≤ P` (in particular,
any Zariskian or Henselian ring homomorphism), the kernel of `f` lies in the Jacobson radical
of `R`. -/
lemma ker_le_jacobson (hZar : CommRingCat.isLocalIso.{u} ≤ P)
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (hf : f.IsHenselianAlong P) :
    RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R) := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  have huy : IsUnit (f (x * y + 1)) := by
    rw [map_add, map_mul, hx, zero_mul, map_one, zero_add]
    exact isUnit_one
  let uy : R →+* Localization.Away (x * y + 1) := algebraMap R (Localization.Away (x * y + 1))
  have hPy : P (CommRingCat.ofHom uy) := by
    apply hZar
    change uy.IsLocalIso
    rw [RingHom.isLocalIso_algebraMap]
    haveI : Algebra.IsStandardOpenImmersion R (Localization.Away (x * y + 1)) :=
      ⟨x * y + 1, inferInstance⟩
    infer_instance
  let vy : Localization.Away (x * y + 1) →+* A :=
    IsLocalization.Away.lift (x * y + 1) huy
  have hvy : vy.comp uy = f :=
    RingHom.ext fun z ↦ IsLocalization.Away.lift_eq (x * y + 1) huy z
  obtain ⟨sy, hsy, -⟩ := hf uy hPy vy hvy
  have hunit : IsUnit (uy (x * y + 1)) := IsLocalization.Away.algebraMap_isUnit (x * y + 1)
  have hmap := hunit.map sy
  rwa [← RingHom.comp_apply, hsy, RingHom.id_apply] at hmap

end RingHom.IsHenselianAlong

namespace RingHom.IsZariskian

/-- The kernel of any Zariskian ring homomorphism lies in the Jacobson radical. -/
lemma ker_le_jacobson {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.IsZariskian) : RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R) :=
  RingHom.IsHenselianAlong.ker_le_jacobson le_rfl hf

/-- If `R → R ⧸ I` is Zariskian, then `I` lies in the Jacobson radical of `R`. -/
lemma le_jacobson_of_quotient {R : Type u} [CommRing R] {I : Ideal R}
    (hI : (Ideal.Quotient.mk I).IsZariskian) : I ≤ Ideal.jacobson (⊥ : Ideal R) := by
  simpa [Ideal.mk_ker] using hI.ker_le_jacobson

end RingHom.IsZariskian

namespace RingHom.IsHenselian

/-- For **any** Henselian ring homomorphism `f : R →+* A`, `(R, RingHom.ker f)` is a Henselian
pair (`HenselianRing R (RingHom.ker f)`). -/
theorem henselianRing_ker {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.IsHenselian) : HenselianRing R (RingHom.ker f) := by
  refine henselian_if_exists_section R (RingHom.ker f)
    (Ideal.jacobson_bot (R := R) ▸ hf.isZariskian.ker_le_jacobson) fun C _ _ _ g ↦ ?_
  let fbar : R ⧸ RingHom.ker f →+* A :=
    Ideal.Quotient.lift (RingHom.ker f) f (fun _ h ↦ h)
  have hfbar_inj : Function.Injective fbar := RingHom.kerLift_injective f
  let v : C →+* A := fbar.comp g.toRingHom
  have hv : v.comp (algebraMap R C) = f :=
    RingHom.ext fun x ↦ by
      change fbar (g (algebraMap R C x)) = f x
      rw [g.commutes]
      rfl
  have hC : CommRingCat.etale.{u} (CommRingCat.ofHom (algebraMap R C)) := by
    change (algebraMap R C).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  obtain ⟨s, hs1, hs2⟩ := hf (algebraMap R C) hC v hv
  refine ⟨{ toRingHom := s, commutes' := fun x ↦ RingHom.congr_fun hs1 x }, ?_⟩
  ext c
  apply hfbar_inj
  exact RingHom.congr_fun hs2 c

/-- If `Ideal.Quotient.mk I : R →+* R ⧸ I` is Henselian, then `(R, I)` is a Henselian pair. -/
theorem henselianRing_of_quotient {R : Type u} [CommRing R] {I : Ideal R}
    (hI : (Ideal.Quotient.mk I).IsHenselian) : HenselianRing R I := by
  simpa [Ideal.mk_ker] using hI.henselianRing_ker

end RingHom.IsHenselian

/-! ## Section 2: Construction and universal property of `HenselizationAlong P R A` -/

namespace HenselizationAlong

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

/-- **The `P`-Henselization is `P`-Henselian**: the canonical homomorphism
`toBase : HenselizationAlong P R A →+* A` satisfies `RingHom.IsHenselianAlong P`. -/
theorem isHenselianAlong_toBase :
    (toBase P R A).toRingHom.IsHenselianAlong P := by
  intro C _ u hu v hv
  let J := SmallModel.{u} (Index P R A)
  let D : J ⥤ CommRingCat.{u} := diagram P R A ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  let c : Cocone D := (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).mapCocone
    (colimit.cocone (diagram P R A))
  have hc : IsColimit c :=
    isColimitOfPreserves (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
      (colimit.isColimit (diagram P R A))
  obtain ⟨j, C₀, f₀, w₀, hpo, hf₀⟩ :=
    P.exists_isPushout_of_isFiltered hc (CommRingCat.ofHom u) hu
  let x : Index P R A := (equivSmallModel.{u} (Index P R A)).inverse.obj j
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

/-- The étale Henselization along `R → A` is Henselian. -/
theorem isHenselian_toBase :
    (toBase CommRingCat.etale.{u} R A).toRingHom.IsHenselian :=
  isHenselianAlong_toBase CommRingCat.etale.{u} R A

/-- The Zariskization along `R → A` is Zariskian. -/
theorem isZariskian_toBase :
    (toBase CommRingCat.isLocalIso.{u} R A).toRingHom.IsZariskian :=
  isHenselianAlong_toBase CommRingCat.isLocalIso.{u} R A

/-- **Universal property of `HenselizationAlong P R A`** (ring-homomorphism form):
for every ring `S`, ring homomorphism `φ : R →+* S`, and `P`-Henselian ring homomorphism
`g : S →+* A` with `g ∘ φ = algebraMap R A`, there is a unique ring homomorphism
`ψ : H_P(R → A) →+* S` satisfying `ψ ∘ algebraMap R _ = φ` and `g ∘ ψ = toBase`. -/
theorem existsUnique_lift {S : Type u} [CommRing S] (φ : R →+* S) (g : S →+* A)
    (hg : g.IsHenselianAlong P) (hsq : g.comp φ = algebraMap R A) :
    ∃! ψ : HenselizationAlong P R A →+* S,
      ψ.comp (algebraMap R (HenselizationAlong P R A)) = φ ∧
      g.comp ψ = (toBase P R A).toRingHom :=
  hg.existsUnique_lift_of_ind (algebraMap R (HenselizationAlong P R A)) (ind_mem P R A) φ
    (toBase P R A).toRingHom (by
      ext r
      change toBase P R A (algebraMap R (HenselizationAlong P R A) r) = (g.comp φ) r
      rw [(toBase P R A).commutes r, hsq])

/-- **Universal property of `HenselizationAlong P R A`** (`AlgHom` form):
given an `R`-algebra `S` and an `R`-algebra map `g : S →ₐ[R] A` that is `P`-Henselian,
there is a canonical `R`-algebra homomorphism `HenselizationAlong P R A →ₐ[R] S` over `A`. -/
def lift {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) :
    HenselizationAlong P R A →ₐ[R] S where
  toRingHom := (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose
  commutes' r := RingHom.congr_fun
    (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose_spec.1.1 r

@[simp]
lemma comp_lift {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) :
    g.comp (lift P R A g hg) = toBase P R A :=
  AlgHom.coe_ringHom_injective
    (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose_spec.1.2

@[simp]
lemma lift_apply {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) (x : HenselizationAlong P R A) :
    g (lift P R A g hg x) = toBase P R A x :=
  AlgHom.congr_fun (comp_lift P R A g hg) x

/-- Uniqueness part of the universal property of `HenselizationAlong P R A`. -/
theorem lift_unique {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) (ψ : HenselizationAlong P R A →ₐ[R] S)
    (hψ : g.comp ψ = toBase P R A) :
    ψ = lift P R A g hg := by
  apply AlgHom.coe_ringHom_injective
  exact (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose_spec.2
    ψ.toRingHom ⟨ψ.comp_algebraMap, congrArg AlgHom.toRingHom hψ⟩

/-- **Adjunction / universal bijection in the slice category over `A`**:
for any `P`-Henselian ring homomorphism `g : S →+* A`, precomposition with
`algebraMap R (H_P(R → A))` induces a bijection between ring homomorphisms
`H_P(R → A) →+* S` over `A` and ring homomorphisms `R →+* S` over `A`. -/
def liftEquiv {S : Type u} [CommRing S] (g : S →+* A) (hg : g.IsHenselianAlong P) :
    { ψ : HenselizationAlong P R A →+* S // g.comp ψ = (toBase P R A).toRingHom } ≃
      { φ : R →+* S // g.comp φ = algebraMap R A } where
  toFun ψ :=
    ⟨ψ.1.comp (algebraMap R (HenselizationAlong P R A)), by
      rw [← RingHom.comp_assoc, ψ.2]
      exact (toBase P R A).comp_algebraMap⟩
  invFun φ :=
    ⟨(existsUnique_lift P R A φ.1 g hg φ.2).choose,
      (existsUnique_lift P R A φ.1 g hg φ.2).choose_spec.1.2⟩
  left_inv ψ := by
    apply Subtype.ext
    exact ((existsUnique_lift P R A (ψ.1.comp (algebraMap R _)) g hg (by
      rw [← RingHom.comp_assoc, ψ.2]; exact (toBase P R A).comp_algebraMap)).choose_spec.2
      ψ.1 ⟨rfl, ψ.2⟩).symm
  right_inv φ := by
    apply Subtype.ext
    exact (existsUnique_lift P R A φ.1 g hg φ.2).choose_spec.1.1

/-- **Characterization of `P`-Henselian ring homomorphisms**: `algebraMap R A` is `P`-Henselian
if and only if `algebraMap R (HenselizationAlong P R A)` is bijective. -/
theorem isHenselianAlong_iff_bijective_algebraMap :
    (algebraMap R A).IsHenselianAlong P ↔
      Function.Bijective (algebraMap R (HenselizationAlong P R A)) := by
  constructor
  · intro hRA
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ :=
      existsUnique_lift P R A (RingHom.id R) (algebraMap R A) hRA (RingHom.comp_id _)
    have hr_right : (algebraMap R (HenselizationAlong P R A)).comp r = RingHom.id _ := by
      refine (isHenselianAlong_toBase P R A).eq_of_comp_ind_eq
        (algebraMap R (HenselizationAlong P R A)) (ind_mem P R A) _ _ ?_ ?_
      · rw [RingHom.comp_assoc, hr1, RingHom.comp_id, RingHom.id_comp]
      · rw [← RingHom.comp_assoc, show (toBase P R A).toRingHom.comp
          (algebraMap R (HenselizationAlong P R A)) = algebraMap R A from
            (toBase P R A).comp_algebraMap, hr2, RingHom.comp_id]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨r, fun x ↦ RingHom.congr_fun hr1 x, fun y ↦ RingHom.congr_fun hr_right y⟩
  · intro hbij
    let e : R ≃+* HenselizationAlong P R A := RingEquiv.ofBijective _ hbij
    have heq : (toBase P R A).toRingHom.comp e.toRingHom = algebraMap R A :=
      (toBase P R A).comp_algebraMap
    rw [← heq]
    exact (isHenselianAlong_toBase P R A).of_comp_ringEquiv e

/-- **Universal bijection for `Ind-P`-algebras over `R`**: postcomposition with `toBase` is a
bijection `(D →ₐ[R] H_P(R → A)) ≃ (D →ₐ[R] A)`. -/
def algHomEquiv_of_ind {D : Type u} [CommRing D] [Algebra R D]
    (hD : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R D))) :
    (D →ₐ[R] HenselizationAlong P R A) ≃ (D →ₐ[R] A) where
  toFun s := (toBase P R A).comp s
  invFun h :=
    { toRingHom := ((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
        (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A)) h.toRingHom
        (by ext r; simp)).choose
      commutes' := fun r ↦ RingHom.congr_fun
        ((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
          (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A)) h.toRingHom
          (by ext r; simp)).choose_spec.1.1 r }
  left_inv s := by
    apply AlgHom.coe_ringHom_injective
    exact (((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
      (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A))
      ((toBase P R A).comp s).toRingHom
      (by ext r; simp)).choose_spec.2
      s.toRingHom ⟨s.comp_algebraMap, rfl⟩).symm
  right_inv h := by
    apply AlgHom.coe_ringHom_injective
    exact ((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
      (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A)) h.toRingHom
      (by ext r; simp)).choose_spec.1.2

/-- **Universal bijection for `P`-algebras over `R`**: postcomposition with `toBase` is a
bijection `(B →ₐ[R] H_P(R → A)) ≃ (B →ₐ[R] A)`. -/
def algHomEquiv_of_mem {B : Type u} [CommRing B] [Algebra R B]
    (hB : P (CommRingCat.ofHom (algebraMap R B))) :
    (B →ₐ[R] HenselizationAlong P R A) ≃ (B →ₐ[R] A) :=
  algHomEquiv_of_ind P R A (MorphismProperty.le_ind.{u} P _ hB)

/-- **Universal bijection for `Ind-P`-algebras over `H_P(R → A)`**: postcomposition with `toBase`
is a bijection `(D →ₐ[H] H) ≃ (D →ₐ[H] A)`. -/
def algHomEquiv_of_ind_over {D : Type u} [CommRing D]
    [Algebra (HenselizationAlong P R A) D]
    (hD : MorphismProperty.ind.{u} P
      (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) D))) :
    letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
    (D →ₐ[HenselizationAlong P R A] HenselizationAlong P R A) ≃
      (D →ₐ[HenselizationAlong P R A] A) :=
  letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
  { toFun := fun s ↦
      { toRingHom := (toBase P R A).toRingHom.comp s.toRingHom
        commutes' := fun h ↦ by
          change toBase P R A (s (algebraMap _ D h)) = toBase P R A h
          rw [s.commutes]; rfl }
    invFun := fun h ↦
      { toRingHom := ((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
          (algebraMap _ D) hD h.toRingHom h.comp_algebraMap).choose
        commutes' := fun x ↦ RingHom.congr_fun
          ((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
            (algebraMap _ D) hD h.toRingHom h.comp_algebraMap).choose_spec.1.1 x }
    left_inv := fun s ↦ by
      apply AlgHom.coe_ringHom_injective
      exact (((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
        (algebraMap _ D) hD ((toBase P R A).toRingHom.comp s.toRingHom)
        (by ext x; simp)).choose_spec.2
        s.toRingHom ⟨s.comp_algebraMap, rfl⟩).symm
    right_inv := fun h ↦ by
      apply AlgHom.coe_ringHom_injective
      exact ((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
        (algebraMap _ D) hD h.toRingHom h.comp_algebraMap).choose_spec.1.2 }

/-- **Universal bijection for `P`-algebras over `H_P(R → A)`**. -/
def algHomEquiv_of_mem_over {C : Type u} [CommRing C]
    [Algebra (HenselizationAlong P R A) C]
    (hC : P (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) C))) :
    letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
    (C →ₐ[HenselizationAlong P R A] HenselizationAlong P R A) ≃
      (C →ₐ[HenselizationAlong P R A] A) :=
  algHomEquiv_of_ind_over P R A (MorphismProperty.le_ind.{u} P _ hC)

/-- **Functoriality**: given a tower `R → S → A`, the universal property induces a canonical
ring homomorphism `H_P(R → A) →+* H_P(S → A)` over `A`. -/
def mapRingHom (S : Type u) [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A] :
    HenselizationAlong P R A →+* HenselizationAlong P S A :=
  (existsUnique_lift P R A
    ((algebraMap S (HenselizationAlong P S A)).comp (algebraMap R S))
    (toBase P S A).toRingHom
    (isHenselianAlong_toBase P S A)
    (by ext r; simp [IsScalarTower.algebraMap_apply R S A])).choose

@[simp]
lemma toBase_comp_mapRingHom (S : Type u) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] :
    (toBase P S A).toRingHom.comp (mapRingHom P R A S) = (toBase P R A).toRingHom :=
  (existsUnique_lift P R A
    ((algebraMap S (HenselizationAlong P S A)).comp (algebraMap R S))
    (toBase P S A).toRingHom
    (isHenselianAlong_toBase P S A)
    (by ext r; simp [IsScalarTower.algebraMap_apply R S A])).choose_spec.1.2

@[simp]
lemma toBase_map (S : Type u) [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
    (x : HenselizationAlong P R A) :
    toBase P S A (mapRingHom P R A S x) = toBase P R A x :=
  RingHom.congr_fun (toBase_comp_mapRingHom P R A S) x

@[simp]
lemma mapRingHom_algebraMap (S : Type u) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] (r : R) :
    mapRingHom P R A S (algebraMap R (HenselizationAlong P R A) r) =
      algebraMap S (HenselizationAlong P S A) (algebraMap R S r) :=
  RingHom.congr_fun
    (existsUnique_lift P R A
      ((algebraMap S (HenselizationAlong P S A)).comp (algebraMap R S))
      (toBase P S A).toRingHom
      (isHenselianAlong_toBase P S A)
      (by ext r; simp [IsScalarTower.algebraMap_apply R S A])).choose_spec.1.1 r

/-- **Invariance under `Ind-P` base change**: if `R → S` is `Ind-P` and `R → S → A` commutes,
then `H_P(R → A) → H_P(S → A)` is bijective. -/
theorem bijective_map_of_ind (S : Type u) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A]
    (hS : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R S))) :
    Function.Bijective (mapRingHom P R A S) := by
  -- Lift `R → S` along the `P`-Henselian map `H_P(R → A) → A` to `φ : S → H_P(R → A)`.
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := (isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
    (algebraMap R S) hS (algebraMap R (HenselizationAlong P R A)) (algebraMap S A)
    (by ext r; simp [IsScalarTower.algebraMap_apply R S A])
  -- Lift `S → H_P(S → A)` along `H_P(R → A) → A` over `φ : S → H_P(R → A)`.
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ :=
    existsUnique_lift P S A φ (toBase P R A).toRingHom (isHenselianAlong_toBase P R A) hφ2
  have hleft : ψ.comp (mapRingHom P R A S) = RingHom.id _ := by
    refine (isHenselianAlong_toBase P R A).eq_of_comp_ind_eq
      (algebraMap R (HenselizationAlong P R A)) (ind_mem P R A) _ _ ?_ ?_
    · ext r
      change ψ (mapRingHom P R A S (algebraMap R _ r)) = algebraMap R _ r
      rw [mapRingHom_algebraMap, ← RingHom.comp_apply, hψ1, ← RingHom.comp_apply, hφ1]
    · rw [← RingHom.comp_assoc, hψ2, toBase_comp_mapRingHom, RingHom.comp_id]
  have hright : (mapRingHom P R A S).comp ψ = RingHom.id _ := by
    have hcompS : (mapRingHom P R A S).comp φ = algebraMap S (HenselizationAlong P S A) := by
      refine (isHenselianAlong_toBase P S A).eq_of_comp_ind_eq (algebraMap R S) hS _ _ ?_ ?_
      · ext r
        have hr := RingHom.congr_fun hφ1 r
        simp only [RingHom.comp_apply] at hr ⊢
        rw [hr, mapRingHom_algebraMap]
      · rw [← RingHom.comp_assoc, toBase_comp_mapRingHom, hφ2]
        exact (toBase P S A).comp_algebraMap.symm
    refine (isHenselianAlong_toBase P S A).eq_of_comp_ind_eq
      (algebraMap S (HenselizationAlong P S A)) (ind_mem P S A) _ _ ?_ ?_
    · rw [RingHom.comp_assoc, hψ1, hcompS, RingHom.id_comp]
    · rw [← RingHom.comp_assoc, toBase_comp_mapRingHom, hψ2, RingHom.comp_id]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, fun x ↦ RingHom.congr_fun hleft x, fun y ↦ RingHom.congr_fun hright y⟩

end Definition

end HenselizationAlong

/-! ## Section 3: Zariskian ring homomorphisms into a product of fields -/

section ProductOfFields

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

namespace RingHom.IsZariskian

variable {H : Type u} [CommRing H] {I : Type u} {K : I → Type u} [∀ i, Field (K i)]
variable {π : H →+* ∀ i, K i}

/-- For any Zariskian homomorphism `π : H →+* ∏ K_i` into a product of fields and any `f : H`,
there exists an idempotent `e : H` such that:
1. `e ∈ Ideal.span {f}` (so `f` is invertible on `eH`),
2. `∀ i, (π f i ≠ 0 → π e i = 1) ∧ (π f i = 0 → π e i = 0)`, and
3. `(1 - e) * f ∈ RingHom.ker π`. -/
theorem exists_idempotent_of_element (hπ : π.IsZariskian) (f : H) :
    ∃ e : H, IsIdempotentElem e ∧ e ∈ Ideal.span ({f} : Set H) ∧
      (∀ i, (π f i ≠ 0 → π e i = 1) ∧ (π f i = 0 → π e i = 0)) ∧
      (1 - e) * f ∈ RingHom.ker π := by
  classical
  let L₁ := Localization.Away f
  let L₂ := Localization.Away (1 - f)
  let u : H →+* L₁ × L₂ := (algebraMap H L₁).prod (algebraMap H L₂)
  have hP : CommRingCat.isLocalIso.{u} (CommRingCat.ofHom u) := by
    change u.IsLocalIso
    haveI : Algebra.IsStandardOpenImmersion H L₁ := ⟨f, inferInstance⟩
    haveI : Algebra.IsStandardOpenImmersion H L₂ := ⟨1 - f, inferInstance⟩
    exact isLocalIso_prod
  let vi (i : I) : L₁ × L₂ →+* K i :=
    if h : π f i ≠ 0 then
      (IsLocalization.Away.lift f (g := (Pi.evalRingHom K i).comp π)
        (isUnit_iff_ne_zero.mpr h)).comp (RingHom.fst L₁ L₂)
    else
      (IsLocalization.Away.lift (1 - f) (g := (Pi.evalRingHom K i).comp π)
        (isUnit_iff_ne_zero.mpr (by
          rw [RingHom.comp_apply, map_sub, map_one, Pi.evalRingHom_apply, Pi.sub_apply,
            Pi.one_apply]
          change 1 - π f i ≠ 0
          rw [not_not.mp h, sub_zero]
          exact one_ne_zero))).comp (RingHom.snd L₁ L₂)
  let v : L₁ × L₂ →+* (∀ i, K i) := Pi.ringHom vi
  have hv : v.comp u = π := by
    ext x i
    simp only [RingHom.comp_apply, Pi.ringHom_apply, v, u, RingHom.prod_apply, vi]
    split_ifs with h
    · exact IsLocalization.Away.lift_eq f
        (g := (Pi.evalRingHom K i).comp π) (isUnit_iff_ne_zero.mpr h) x
    · exact IsLocalization.Away.lift_eq (1 - f)
        (g := (Pi.evalRingHom K i).comp π)
        (isUnit_iff_ne_zero.mpr (by
          rw [RingHom.comp_apply, map_sub, map_one, Pi.evalRingHom_apply, Pi.sub_apply,
            Pi.one_apply]
          change 1 - π f i ≠ 0
          rw [not_not.mp h, sub_zero]
          exact one_ne_zero)) x
  obtain ⟨s, hs, hvs⟩ := hπ u hP v hv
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
  have hker : (1 - e) * f ∈ RingHom.ker π := by
    rw [RingHom.mem_ker]
    ext i
    rw [map_mul, map_sub, map_one]
    change (1 - π e i) * π f i = 0
    rcases eq_or_ne (π f i) 0 with h | h
    · rw [h, mul_zero]
    · rw [(hπe i).1 h, sub_self, zero_mul]
  exact ⟨e, he_idem, he_span, hπe, hker⟩

/-- For any Zariskian homomorphism `π : H →+* ∏ K_i` into a product of fields, the Jacobson
radical of `H` equals `ker π`. -/
theorem jacobson_eq_ker (hπ : π.IsZariskian) :
    Ideal.jacobson (⊥ : Ideal H) = RingHom.ker π := by
  refine le_antisymm ?_ hπ.ker_le_jacobson
  intro f hf
  obtain ⟨e, he_idem, he_span, -, hker⟩ := hπ.exists_idempotent_of_element f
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
lemma exists_idempotent_mul_mem_jacobson (hπ : π.IsZariskian) (f : H) :
    ∃ e : H, IsIdempotentElem e ∧ e ∈ Ideal.span ({f} : Set H) ∧
      (1 - e) * f ∈ Ideal.jacobson (⊥ : Ideal H) := by
  obtain ⟨e, h1, h2, -, h3⟩ := hπ.exists_idempotent_of_element f
  exact ⟨e, h1, h2, hπ.jacobson_eq_ker ▸ h3⟩

/-- For any maximal ideal `m` of `H`, if `e ∈ (f)` and `(1 - e) * f ∈ jacobson ⊥`, then
`f ∈ m ↔ e ∈ m`. -/
lemma mem_maximal_iff_idempotent {m : Ideal H} [m.IsMaximal] {f e : H}
    (he_span : e ∈ Ideal.span ({f} : Set H))
    (hker : (1 - e) * f ∈ Ideal.jacobson (⊥ : Ideal H)) :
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
lemma isMaximal_of_jacobson_le (hπ : π.IsZariskian) {p : Ideal H} [p.IsPrime]
    (hp : Ideal.jacobson (⊥ : Ideal H) ≤ p) : p.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨p.ne_top_iff_one.mp ‹p.IsPrime›.ne_top, fun J x hle hxp hxJ ↦ ?_⟩
  obtain ⟨e, -, he_span, -, hker⟩ := hπ.exists_idempotent_of_element x
  have hkerJ : (1 - e) * x ∈ p := hp (hπ.jacobson_eq_ker ▸ hker)
  have h1e_not : 1 - e ∉ p → x ∈ p := fun h ↦ (‹p.IsPrime›.mem_or_mem hkerJ).resolve_left h
  have h1e_mem : 1 - e ∈ p := by_contra fun h ↦ hxp (h1e_not h)
  have heJ : e ∈ J := by
    rw [Ideal.mem_span_singleton] at he_span
    obtain ⟨c, rfl⟩ := he_span
    exact Ideal.mul_mem_right c J hxJ
  have h1 : (1 - e) + e = 1 := sub_add_cancel 1 e
  rw [← h1]
  exact J.add_mem (hle h1e_mem) heJ

/-- For any maximal ideal `m` of `H`, the localization map `H → Hₘ` is surjective. -/
lemma surjective_algebraMap_localization_atPrime (hπ : π.IsZariskian)
    (m : Ideal H) [m.IsMaximal] :
    Function.Surjective (algebraMap H (Localization.AtPrime m)) := by
  intro y
  obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
  obtain ⟨e, he_idem, he_span, hker⟩ := hπ.exists_idempotent_mul_mem_jacobson s
  have he_not : e ∉ m := mt (mem_maximal_iff_idempotent he_span hker).mpr hs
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
theorem zeroLocus_jacobson_eq_closedPoints (hπ : π.IsZariskian) :
    zeroLocus (Ideal.jacobson (⊥ : Ideal H) : Set H) = closedPoints (PrimeSpectrum H) := by
  ext p
  simp only [mem_zeroLocus, SetLike.coe_subset_coe, mem_closedPoints_iff,
    PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  constructor
  · intro h
    exact hπ.isMaximal_of_jacobson_le h
  · intro hmax
    haveI : p.asIdeal.IsMaximal := hmax
    intro x hx
    exact mem_maximal_of_mem_jacobson_bot hx

/-- If `π : H →+* ∏ K_i` is Zariskian into a product of fields, then `H` is a **w-local ring**. -/
theorem isWLocalRing (hπ : π.IsZariskian) : IsWLocalRing H := by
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
    obtain ⟨e, he_idem, he_span, hker⟩ := hπ.exists_idempotent_mul_mem_jacobson f
    have he₁ : e ∈ m₁ := (mem_maximal_iff_idempotent he_span hker).mp hf
    have h1e_not₁ : 1 - e ∉ m₁ := fun h ↦
      m₁.ne_top_iff_one.mp ‹m₁.IsMaximal›.ne_top (by simpa using m₁.add_mem h he₁)
    have h1e_notq : 1 - e ∉ q.asIdeal := fun h ↦ h1e_not₁ (h1 h)
    have he_q : e ∈ q.asIdeal := by
      have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_idem.eq, sub_self]
      have h0q : (1 - e) * e ∈ q.asIdeal := by rw [h0]; exact q.asIdeal.zero_mem
      exact (q.isPrime.mem_or_mem h0q).resolve_left h1e_notq
    exact (mem_maximal_iff_idempotent he_span hker).mpr (h2 he_q)
  · rw [← hπ.zeroLocus_jacobson_eq_closedPoints]
    exact isClosed_zeroLocus _

/-- `π : H →+* ∏ K_i` restricts to a bijection between idempotents of `H` and subsets of `I`. -/
theorem existsUnique_idempotent_of_subset (hπ : π.IsZariskian) (S : Set I) :
    ∃! e : H, IsIdempotentElem e ∧ ∀ i, (i ∈ S → π e i = 1) ∧ (i ∉ S → π e i = 0) := by
  classical
  have huniq : ∀ e₁ e₂ : H, IsIdempotentElem e₁ → IsIdempotentElem e₂ →
      π e₁ = π e₂ → e₁ = e₂ := by
    intro e₁ e₂ h₁ h₂ hπeq
    have hsub : e₁ - e₂ ∈ Ideal.jacobson (⊥ : Ideal H) := by
      rw [hπ.jacobson_eq_ker, RingHom.mem_ker, map_sub, hπeq, sub_self]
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
  have hP : CommRingCat.isLocalIso.{u} (CommRingCat.ofHom u) := by
    change u.IsLocalIso
    exact isLocalIso_prod
  let vi (i : I) : H × H →+* K i :=
    if i ∈ S then (Pi.evalRingHom K i).comp (π.comp (RingHom.fst H H))
    else (Pi.evalRingHom K i).comp (π.comp (RingHom.snd H H))
  let v : H × H →+* (∀ i, K i) := Pi.ringHom vi
  have hv : v.comp u = π := by
    ext x i
    simp only [RingHom.comp_apply, Pi.ringHom_apply, v, u, RingHom.prod_apply, vi,
      Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> rfl
  obtain ⟨s, -, hvs⟩ := hπ u hP v hv
  have hs_π : ∀ i, (i ∈ S → π (s (1, 0)) i = 1) ∧ (i ∉ S → π (s (1, 0)) i = 0) := by
    intro i
    have h1 : π (s (1, 0)) = v (1, 0) := RingHom.congr_fun hvs (1, 0)
    constructor
    · intro hi
      rw [h1]
      simp only [v, Pi.ringHom_apply, vi, if_pos hi, RingHom.comp_apply, Pi.evalRingHom_apply]
      exact congrFun (map_one π) i
    · intro hi
      rw [h1]
      simp only [v, Pi.ringHom_apply, vi, if_neg hi, RingHom.comp_apply, Pi.evalRingHom_apply]
      exact congrFun (map_zero π) i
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

/-- If `π : H →+* ∏ K_i` is Zariskian into a product of fields, then `π₀(Spec H)` is
**extremally disconnected**. -/
theorem extremallyDisconnected_connectedComponents (hπ : π.IsZariskian) :
    ExtremallyDisconnected (_root_.ConnectedComponents (PrimeSpectrum H)) := by
  classical
  haveI : IsWLocalRing H := hπ.isWLocalRing
  suffices hED : ExtremallyDisconnected (closedPoints (PrimeSpectrum H)) by
    exact extremallyDisconnected_of_homeo
      (WLocalSpace.closedPointsHomeomorph (X := PrimeSpectrum H))
  refine ⟨fun U hU ↦ ?_⟩
  let clopen (e : H) : Set (closedPoints (PrimeSpectrum H)) :=
    { x | e ∉ x.val.asIdeal }
  let S : Set I :=
    { i | ∃ e : H, IsIdempotentElem e ∧ clopen e ⊆ U ∧ π e i = 1 }
  obtain ⟨eU, ⟨heU_idem, heU_π⟩, -⟩ := hπ.existsUnique_idempotent_of_subset S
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
    obtain ⟨e, he_idem, he_span, hker⟩ := hπ.exists_idempotent_mul_mem_jacobson f
    have hcl_eq : clopen e = { y : closedPoints (PrimeSpectrum H) | f ∉ y.val.asIdeal } := by
      ext y
      haveI : y.val.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal y.val).mp (mem_closedPoints_iff.mp y.2)
      simp only [clopen, Set.mem_setOf_eq, mem_maximal_iff_idempotent he_span hker]
    have hcl_sub : clopen e ⊆ Subtype.val ⁻¹' V := by
      intro y hy
      rw [hcl_eq] at hy
      exact hfV hy
    have hprod_eq : e * eU = e := by
      have h1 : IsIdempotentElem (e * eU) := he_idem.mul heU_idem
      have he_val (i : I) : π e i = 0 ∨ π e i = 1 :=
        eq_zero_or_one_of_mul_self (by simpa [map_mul] using congrFun (congrArg π he_idem.eq) i)
      have hπprod : ∀ i, (π e i = 1 → π (e * eU) i = 1) ∧ (π e i ≠ 1 → π (e * eU) i = 0) := by
        intro i
        constructor
        · intro h1'
          have hiS : i ∈ S := ⟨e, he_idem, hcl_sub, h1'⟩
          rw [map_mul, Pi.mul_apply, h1', (heU_π i).1 hiS, mul_one]
        · intro hne
          have h0 : π e i = 0 := (he_val i).resolve_right hne
          rw [map_mul, Pi.mul_apply, h0, zero_mul]
      have h2 : ∀ i, (π e i = 1 → π e i = 1) ∧ (π e i ≠ 1 → π e i = 0) := fun i ↦
        ⟨_root_.id, fun hne ↦ (he_val i).resolve_right hne⟩
      obtain ⟨_, _, huniqS⟩ := hπ.existsUnique_idempotent_of_subset { i | π e i = 1 }
      exact (huniqS (e * eU) ⟨h1, hπprod⟩).trans (huniqS e ⟨he_idem, h2⟩).symm
    have hex : e ∉ x.val.asIdeal := by
      haveI : x.val.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal x.val).mp (mem_closedPoints_iff.mp x.2)
      exact mt (mem_maximal_iff_idempotent he_span hker).mpr hfx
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
    obtain ⟨e', he'_idem, he'_span, hker'⟩ := hπ.exists_idempotent_mul_mem_jacobson g
    haveI : x.val.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x.val).mp (mem_closedPoints_iff.mp x.2)
    have he'x : e' ∉ x.val.asIdeal :=
      mt (mem_maximal_iff_idempotent he'_span hker').mpr hgx
    have hprod_not : eU * e' ∉ x.val.asIdeal :=
      fun h ↦ (x.val.isPrime.mem_or_mem h).elim hx he'x
    have hprod_ne : π (eU * e') ≠ 0 := by
      intro h0
      have hjac : eU * e' ∈ Ideal.jacobson (⊥ : Ideal H) := hπ.jacobson_eq_ker.symm ▸ h0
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
      rw [hπ.jacobson_eq_ker, RingHom.mem_ker]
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
    have hy_g : g ∉ m := mt (mem_maximal_iff_idempotent he'_span hker').mp hy_e'
    exact ⟨y, hgV hy_g, he_sub hy_e⟩
  rw [hcl_eq_clopen]
  exact hclopen_open eU

end RingHom.IsZariskian

namespace HenselizationAlong

variable (P : MorphismProperty CommRingCat.{u}) [GoodProperty P]
variable (R : Type u) [CommRing R]
variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [Algebra R (∀ i, K i)]

/-- For `H = H_P(R → ∏ K_i)` with `isLocalIso ≤ P`, the Jacobson radical of `H` equals `ker π`. -/
theorem jacobson_eq_ker_toBase (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i))) =
      RingHom.ker (toBase P R (∀ i, K i)).toRingHom :=
  RingHom.IsZariskian.jacobson_eq_ker ((isHenselianAlong_toBase P R (∀ i, K i)).mono hZar)

/-- `H = H_P(R → ∏ K_i)` is a **w-local ring** for any `P ≥ isLocalIso`. -/
theorem isWLocalRing (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    IsWLocalRing (HenselizationAlong P R (∀ i, K i)) :=
  RingHom.IsZariskian.isWLocalRing ((isHenselianAlong_toBase P R (∀ i, K i)).mono hZar)

/-- `π₀(Spec H)` is **extremally disconnected** for `H = H_P(R → ∏ K_i)` (`isLocalIso ≤ P`). -/
theorem extremallyDisconnected_connectedComponents (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    ExtremallyDisconnected
      (_root_.ConnectedComponents (PrimeSpectrum (HenselizationAlong P R (∀ i, K i)))) :=
  RingHom.IsZariskian.extremallyDisconnected_connectedComponents
    ((isHenselianAlong_toBase P R (∀ i, K i)).mono hZar)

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

end HenselizationAlong

end ProductOfFields

/-! ## Section 4: Ind-Zariski cover (`ZariskizationCover`) -/

namespace HenselizationAlong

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

end HenselizationAlong

/-! ## Section 5: Henselian homomorphisms into a product of fields & W-contractible cover -/

namespace RingHom.IsHenselian

section ProductOfFields

variable {H : Type u} [CommRing H] {I : Type u} {K : I → Type u} [∀ i, Field (K i)]
variable {π : H →+* ∀ i, K i}

/-- For any Henselian homomorphism `π : H →+* ∏ K_i` into a product of fields,
`(H, Ideal.jacobson ⊥)` is a Henselian pair. -/
theorem henselianRing_jacobson (hπ : π.IsHenselian) :
    HenselianRing H (Ideal.jacobson (⊥ : Ideal H)) := by
  rw [hπ.isZariskian.jacobson_eq_ker]
  exact hπ.henselianRing_ker

/-- For any Henselian homomorphism `π : H →+* ∏ K_i` into a product of fields and every maximal
ideal `m` of `H`, the localization `Hₘ` is a Henselian local ring. -/
theorem henselianLocalRing_localization (hπ : π.IsHenselian)
    (m : Ideal H) [m.IsMaximal] :
    HenselianLocalRing (Localization.AtPrime m) := by
  classical
  haveI : Nontrivial H :=
    ⟨⟨0, 1, fun h ↦ ‹m.IsMaximal›.ne_top
      (Ideal.eq_top_of_isUnit_mem m (h ▸ m.zero_mem) isUnit_one)⟩⟩
  haveI : HenselianRing H (Ideal.jacobson (⊥ : Ideal H)) := hπ.henselianRing_jacobson
  refine HenselianLocalRing.mk fun p hp_monic a₀ ha₀_mem ha₀_unit ↦ ?_
  by_cases hdeg : p.natDegree = 0
  · exfalso
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hdeg
    rw [hp1, Polynomial.eval_one] at ha₀_mem
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ ha₀_mem isUnit_one)
  have hsurj : Function.Surjective (algebraMap H (Localization.AtPrime m)) :=
    hπ.isZariskian.surjective_algebraMap_localization_atPrime m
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
    hπ.isZariskian.exists_idempotent_mul_mem_jacobson (f.eval b₀)
  obtain ⟨e', he'_idem, he'_span, hker'⟩ :=
    hπ.isZariskian.exists_idempotent_mul_mem_jacobson (f.derivative.eval b₀)
  have he₁_mem : e₁ ∈ m := (RingHom.IsZariskian.mem_maximal_iff_idempotent he₁_span hker₁).mp hfb₀
  have he'_not : e' ∉ m :=
    mt (RingHom.IsZariskian.mem_maximal_iff_idempotent he'_span hker').mpr hf'b₀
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

end ProductOfFields

section ProductOfAlgClosed

variable {H : Type u} [CommRing H] {I : Type u} {K : I → Type u}
  [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
variable {π : H →+* ∀ i, K i}

/-- **Direct retraction property**: if `π : H →+* ∏ K_i` is Henselian into a product of
algebraically closed fields, then EVERY faithfully flat ind-étale `H`-algebra `D` admits a
retraction `D →+* H`. -/
theorem exists_retraction_of_indEtale_faithfullyFlat (hπ : π.IsHenselian)
    (D : Type u) [CommRing D] [Algebra H D]
    [Algebra.IndEtale H D] [Module.FaithfullyFlat H D] :
    ∃ f : D →+* H, f.comp (algebraMap H D) = RingHom.id H := by
  classical
  have hcoord : ∀ i : I, ∃ vi : D →+* K i,
      vi.comp (algebraMap H D) = (Pi.evalRingHom K i).comp π := by
    intro i
    let πi : H →+* K i := (Pi.evalRingHom K i).comp π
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
  let v : D →+* (∀ i, K i) := Pi.ringHom (fun i ↦ (hcoord i).choose)
  have hv : v.comp (algebraMap H D) = π := by
    ext x i
    exact RingHom.congr_fun (hcoord i).choose_spec x
  have hD : MorphismProperty.ind.{u} CommRingCat.etale.{u}
      (CommRingCat.ofHom (algebraMap H D)) := by
    rwa [← RingHom.IndEtale.iff_ind_etale, RingHom.IndEtale.algebraMap_iff]
  obtain ⟨f, ⟨hf1, -⟩, -⟩ := hπ.existsUnique_retraction_of_ind (algebraMap H D) hD v hv
  exact ⟨f, hf1⟩

/-- For any Henselian homomorphism `π : H →+* ∏ K_i` into a product of algebraically closed
fields and every maximal ideal `m` of `H`, the residue field of `Hₘ` is separably closed. -/
theorem isSepClosed_residueField_localization (hπ : π.IsHenselian)
    (m : Ideal H) [m.IsMaximal] :
    IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime m)) := by
  classical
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
          obtain ⟨a, rfl⟩ := hπ.isZariskian.surjective_algebraMap_localization_atPrime m z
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
    (hπ.isZariskian.exists_idempotent_mul_mem_jacobson (r.coeff k.1)).choose
  have heCoeff_spec (k : Fin N) :=
    (hπ.isZariskian.exists_idempotent_mul_mem_jacobson (r.coeff k.1)).choose_spec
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
      (RingHom.IsZariskian.mem_maximal_iff_idempotent
        (heCoeff_spec k).2.1 (heCoeff_spec k).2.2).mp (hr_mem k.1)
    exact ‹m.IsMaximal›.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem hk hek) isUnit_one)
  have hroot_coord : ∀ i : I, π e₂ i ≠ 0 →
      ∃ α : K i, Polynomial.eval α (f.map ((Pi.evalRingHom K i).comp π)) = 0 ∧
        Polynomial.eval α (f.derivative.map ((Pi.evalRingHom K i).comp π)) ≠ 0 := by
    intro i hi
    let πi : H →+* K i := (Pi.evalRingHom K i).comp π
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
          RingHom.mem_ker.mp (hπ.isZariskian.jacobson_eq_ker ▸ hprod)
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
      letI : Algebra H (K i) := ((Pi.evalRingHom K i).comp π).toAlgebra
      (Henselian.EtaleRootAlgebra.lift f (hroot_coord i h).choose
        (by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (hroot_coord i h).choose_spec.1)
        (isUnit_iff_ne_zero.mpr (by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (hroot_coord i h).choose_spec.2))).toRingHom.comp (RingHom.fst B H)
    else
      ((Pi.evalRingHom K i).comp π).comp (RingHom.snd B H)
  let vEt : B × H →+* (∀ i, K i) := Pi.ringHom vi
  have hvEt : vEt.comp uEt = π := by
    ext x i
    simp only [RingHom.comp_apply, Pi.ringHom_apply, vEt, uEt, RingHom.prod_apply, vi,
      Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs with h
    · letI : Algebra H (K i) := ((Pi.evalRingHom K i).comp π).toAlgebra
      simp only [RingHom.comp_apply]
      exact AlgHom.commutes _ x
    · rfl
  obtain ⟨s, hs1, hs2⟩ := hπ uEt hPEt vEt hvEt
  have hs10 : s (1, 0) = e₂ := by
    obtain ⟨_, _, huniq⟩ := hπ.isZariskian.existsUnique_idempotent_of_subset { i | π e₂ i ≠ 0 }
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
        exact congrFun (map_zero π) i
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

/-- If `π : H →+* ∏ K_i` is Henselian into a product of algebraically closed fields, then `H`
is a **w-strictly local ring**. -/
theorem isWStrictlyLocalRing (hπ : π.IsHenselian) : IsWStrictlyLocalRing H where
  wLocalSpace_primeSepectrum := hπ.isZariskian.isWLocalRing.wLocalSpace_primeSepectrum
  isStrictlyHenselianLocalRing_localization m _ :=
    haveI := hπ.henselianLocalRing_localization m
    ⟨hπ.isSepClosed_residueField_localization m⟩

end ProductOfAlgClosed

end RingHom.IsHenselian

namespace HenselizationAlong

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
  (isHenselian_toBase R
    (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)).isWStrictlyLocalRing

instance :
    ExtremallyDisconnected (_root_.ConnectedComponents (PrimeSpectrum (WContractibleCover R))) :=
  extremallyDisconnected_connectedComponents CommRingCat.etale.{u} R
    (fun p : PrimeSpectrum R ↦ AlgebraicClosure p.asIdeal.ResidueField)
    CommRingCat.isLocalIso_le_etale

/-- Every faithfully flat, ind-étale algebra over `WContractibleCover R` has a retraction
(proved directly from `isHenselian_toBase`). -/
theorem WContractibleCover.exists_retraction
    (D : Type u) [CommRing D] [Algebra (WContractibleCover R) D]
    [Algebra.IndEtale (WContractibleCover R) D] [Module.FaithfullyFlat (WContractibleCover R) D] :
    ∃ f : D →+* WContractibleCover R,
      f.comp (algebraMap (WContractibleCover R) D) = RingHom.id _ := by
  letI : Algebra (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D :=
    ‹Algebra (WContractibleCover R) D›
  haveI : Algebra.IndEtale (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D :=
    ‹Algebra.IndEtale (WContractibleCover R) D›
  haveI : Module.FaithfullyFlat (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D :=
    ‹Module.FaithfullyFlat (WContractibleCover R) D›
  exact (isHenselian_toBase R
    (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField))
    |>.exists_retraction_of_indEtale_faithfullyFlat D

end WContractibleCover

end HenselizationAlong

/-! ## Section 6: Weakly étale rigidity & direct proof of Stacks 097Z -/

namespace RingHom.IsHenselian

/-- **Weakly étale rigidity of Henselian homomorphisms into products of algebraically closed
fields**: if `f₁ : H₁ →+* ∏ K_i` and `f₂ : H₂ →+* ∏ K_i` are Henselian (with each `K_i`
algebraically closed) and `Φ : H₁ →+* H₂` is weakly étale with `f₂ ∘ Φ = f₁`, then `Φ` is
**bijective**. -/
theorem bijective_of_weaklyEtale {H₁ H₂ : Type u} [CommRing H₁] [CommRing H₂]
    {I : Type u} {K : I → Type u} [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
    {f₁ : H₁ →+* ∀ i, K i} {f₂ : H₂ →+* ∀ i, K i}
    (hf₁ : f₁.IsHenselian) (hf₂ : f₂.IsHenselian)
    {Φ : H₁ →+* H₂} (hΦ : Φ.WeaklyEtale) (hcomm : f₂.comp Φ = f₁) :
    Function.Bijective Φ := by
  classical
  letI : Algebra H₁ H₂ := Φ.toAlgebra
  haveI : Algebra.WeaklyEtale H₁ H₂ := RingHom.weaklyEtale_algebraMap_iff.mp hΦ
  have hJ_preimage : (Ideal.jacobson (⊥ : Ideal H₂)).comap Φ = Ideal.jacobson (⊥ : Ideal H₁) := by
    rw [hf₁.isZariskian.jacobson_eq_ker, hf₂.isZariskian.jacobson_eq_ker]
    ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    rw [← RingHom.comp_apply, hcomm]
  have hidem_bij : ∀ e : H₂, IsIdempotentElem e →
      ∃! e₀ : H₁, IsIdempotentElem e₀ ∧ Φ e₀ = e := by
    intro e he
    let U : Set I := { q | f₂ e q = 1 }
    obtain ⟨e₀, ⟨he₀_idem, he₀_π⟩, he₀_uniq⟩ :=
      hf₁.isZariskian.existsUnique_idempotent_of_subset U
    obtain ⟨_, _, he_uniq⟩ :=
      hf₂.isZariskian.existsUnique_idempotent_of_subset U
    have he_π : ∀ q, (q ∈ U → f₂ e q = 1) ∧ (q ∉ U → f₂ e q = 0) := by
      intro q
      have hval : f₂ e q = 0 ∨ f₂ e q = 1 :=
        eq_zero_or_one_of_mul_self (by simpa [map_mul] using congrFun (congrArg f₂ he.eq) q)
      exact ⟨_root_.id, fun hne ↦ hval.resolve_right hne⟩
    refine ⟨e₀, ⟨he₀_idem, ?_⟩, ?_⟩
    · refine (he_uniq (Φ e₀) ⟨he₀_idem.map Φ, fun q ↦ ?_⟩).trans (he_uniq e ⟨he, he_π⟩).symm
      rw [← RingHom.comp_apply, hcomm]; exact he₀_π q
    · intro e₁ ⟨he₁_idem, he₁_eq⟩
      refine he₀_uniq e₁ ⟨he₁_idem, fun q ↦ ?_⟩
      rw [← hcomm, RingHom.comp_apply, he₁_eq]
      exact he_π q
  have hex_max : ∀ (m : Ideal H₁) [m.IsMaximal],
      ∃ (n : Ideal H₂), n.IsMaximal ∧ n.comap Φ = m := by
    intro m hm
    have hne : m.map Φ ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.map] at htop
      obtain ⟨l, hl, hsum⟩ :=
        (Finsupp.mem_span_image_iff_linearCombination H₂ (v := Φ)).mp htop
      have hs_sub : ∀ a ∈ l.support, a ∈ m := fun a ha ↦ (Finsupp.mem_supported H₂ _).mp hl ha
      let eOf (a : H₁) : H₁ := (hf₁.isZariskian.exists_idempotent_mul_mem_jacobson a).choose
      have heOf_spec (a : H₁) := (hf₁.isZariskian.exists_idempotent_mul_mem_jacobson a).choose_spec
      let eProd : H₁ := ∏ a ∈ l.support, (1 - eOf a)
      have heProd_not : eProd ∉ m := by
        intro hmem
        obtain ⟨a, ha_s, ha_mem⟩ := hm.isPrime.prod_mem_iff.mp hmem
        have hea : eOf a ∈ m :=
          (RingHom.IsZariskian.mem_maximal_iff_idempotent
            (heOf_spec a).2.1 (heOf_spec a).2.2).mp (hs_sub a ha_s)
        exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem ha_mem hea)
          isUnit_one)
      have hΦ_jac : Φ eProd ∈ Ideal.jacobson (⊥ : Ideal H₂) := by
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
        have hJ_R : eProd * a ∈ Ideal.jacobson (⊥ : Ideal H₁) := by
          rw [hd, mul_right_comm]
          exact Ideal.mul_mem_right d _ (heOf_spec a).2.2
        rwa [← hJ_preimage, Ideal.mem_comap] at hJ_R
      have heProd_jac : eProd ∈ Ideal.jacobson (⊥ : Ideal H₁) := by
        rwa [← hJ_preimage, Ideal.mem_comap]
      exact heProd_not (mem_maximal_of_mem_jacobson_bot heProd_jac)
    obtain ⟨n, hn_max, hn_le⟩ := Ideal.exists_le_maximal (m.map Φ) hne
    refine ⟨n, hn_max, ?_⟩
    have hle : m ≤ n.comap Φ := Ideal.map_le_iff_le_comap.mp hn_le
    exact (hm.eq_of_le (hn_max.isPrime.comap Φ).ne_top hle).symm
  haveI (m : Ideal H₁) [m.IsMaximal] : (hex_max m).choose.IsPrime :=
    (hex_max m).choose_spec.1.isPrime
  let g_loc (m : Ideal H₁) [m.IsMaximal] :
      H₂ →ₗ[H₁] Localization.AtPrime (hex_max m).choose :=
    (IsScalarTower.toAlgHom H₁ H₂ (Localization.AtPrime (hex_max m).choose)).toLinearMap
  have hloc_n : ∀ (m : Ideal H₁) [m.IsMaximal], IsLocalizedModule m.primeCompl (g_loc m) := by
    intro m hm
    let n : Ideal H₂ := (hex_max m).choose
    haveI hn_max : n.IsMaximal := (hex_max m).choose_spec.1
    have hn_comap : n.comap Φ = m := (hex_max m).choose_spec.2
    refine IsLocalizedModule.mk ?_ ?_ ?_
    · rintro ⟨s, hs⟩
      have hΦs : Φ s ∈ n.primeCompl := by
        change Φ s ∉ n
        rwa [← Ideal.mem_comap, hn_comap]
      have hunit : IsUnit (algebraMap H₁ (Localization.AtPrime n) s) := by
        rw [IsScalarTower.algebraMap_apply H₁ H₂ (Localization.AtPrime n)]
        exact IsLocalization.map_units _ ⟨Φ s, hΦs⟩
      convert hunit.map (Algebra.lmul H₁ (Localization.AtPrime n)).toRingHom
      ext x
      dsimp only [n]
      rw [Module.algebraMap_end_apply, Algebra.smul_def]
      rfl
    · intro z
      obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective n.primeCompl z
      obtain ⟨e, he_idem, he_span, hker⟩ := hf₂.isZariskian.exists_idempotent_mul_mem_jacobson t
      have he_not : e ∉ n :=
        mt (RingHom.IsZariskian.mem_maximal_iff_idempotent he_span hker).mpr ht
      obtain ⟨s, ⟨-, hΦs⟩, -⟩ := hidem_bij e he_idem
      have hs_not : s ∉ m := by
        rw [← hn_comap, Ideal.mem_comap, hΦs]; exact he_not
      rw [Ideal.mem_span_singleton] at he_span
      obtain ⟨c, hct⟩ := he_span
      refine ⟨⟨b * c, ⟨s, hs_not⟩⟩, ?_⟩
      change s • IsLocalization.mk' (Localization.AtPrime n) b ⟨t, ht⟩ =
        algebraMap H₂ (Localization.AtPrime n) (b * c)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply H₁ H₂ (Localization.AtPrime n),
        show algebraMap H₁ H₂ s = Φ s from rfl, hΦs, hct, map_mul,
        mul_comm (algebraMap H₂ (Localization.AtPrime n) t), mul_assoc,
        show algebraMap H₂ (Localization.AtPrime n) t =
          algebraMap H₂ (Localization.AtPrime n) (⟨t, ht⟩ : n.primeCompl) from rfl,
        IsLocalization.mk'_spec', ← map_mul, mul_comm]
    · intro x y hxy
      change algebraMap H₂ (Localization.AtPrime n) x =
        algebraMap H₂ (Localization.AtPrime n) y at hxy
      rw [IsLocalization.eq_iff_exists n.primeCompl] at hxy
      obtain ⟨⟨t, ht⟩, htxy⟩ := hxy
      obtain ⟨e, he_idem, he_span, hker⟩ := hf₂.isZariskian.exists_idempotent_mul_mem_jacobson t
      have he_not : e ∉ n :=
        mt (RingHom.IsZariskian.mem_maximal_iff_idempotent he_span hker).mpr ht
      obtain ⟨s, ⟨-, hΦs⟩, -⟩ := hidem_bij e he_idem
      have hs_not : s ∉ m := by
        rw [← hn_comap, Ideal.mem_comap, hΦs]; exact he_not
      rw [Ideal.mem_span_singleton] at he_span
      obtain ⟨c, hct⟩ := he_span
      refine ⟨⟨s, hs_not⟩, ?_⟩
      change Φ s * x = Φ s * y
      rw [hΦs, hct, mul_comm t c, mul_assoc, mul_assoc, htxy]
  haveI : ∀ (m : Ideal H₁) [m.IsMaximal], IsLocalizedModule m.primeCompl (g_loc m) :=
    fun m _ ↦ hloc_n m
  have hbij_loc : ∀ (m : Ideal H₁) [m.IsMaximal],
      Function.Bijective
        (IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap H₁ (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap H₁ H₂)) := by
    intro m hm
    let n : Ideal H₂ := (hex_max m).choose
    haveI hn_max : n.IsMaximal := (hex_max m).choose_spec.1
    have hn_comap : n.comap Φ = m := (hex_max m).choose_spec.2
    haveI : IsWStrictlyLocalRing H₁ := hf₁.isWStrictlyLocalRing
    have hbij_olivier_aux :
        ∀ (m' : Ideal H₁) [m'.IsMaximal] (hm' : n.comap Φ = m'),
          Function.Bijective (Localization.localRingHom m' n Φ hm'.symm) := by
      rintro m' hm' rfl
      haveI : IsStrictlyHenselianLocalRing (Localization.AtPrime (n.comap (algebraMap H₁ H₂))) :=
        IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization _
      exact Algebra.WeaklyEtale.bijective_localRingHom_of_isStrictlyHenselianLocalRing n
    have hbij_olivier :
        Function.Bijective (Localization.localRingHom m n Φ hn_comap.symm) :=
      hbij_olivier_aux m hn_comap
    have hmap_eq :
        (IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap H₁ (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap H₁ H₂) : Localization.AtPrime m → Localization.AtPrime n) =
        Localization.localRingHom m n Φ hn_comap.symm := by
      let f1 : Localization.AtPrime m →ₗ[H₁] Localization.AtPrime n :=
        IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap H₁ (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap H₁ H₂)
      let f2 : Localization.AtPrime m →ₗ[H₁] Localization.AtPrime n :=
        { toFun := Localization.localRingHom m n Φ hn_comap.symm
          map_add' := map_add _
          map_smul' := fun r x ↦ by
            simp only [Algebra.smul_def, RingHom.id_apply, map_mul]
            congr 1
            exact Localization.localRingHom_to_map m n Φ hn_comap.symm r }
      suffices hlin : f1 = f2 from congrArg DFunLike.coe hlin
      refine IsLocalizedModule.ext m.primeCompl
        (Algebra.linearMap H₁ (Localization.AtPrime m))
        (IsLocalizedModule.map_units (g_loc m)) ?_
      refine LinearMap.ext fun r ↦ ?_
      change f1 (algebraMap H₁ (Localization.AtPrime m) r) =
        Localization.localRingHom m n Φ hn_comap.symm (algebraMap H₁ (Localization.AtPrime m) r)
      rw [Localization.localRingHom_to_map]
      exact IsLocalizedModule.map_apply m.primeCompl
        (Algebra.linearMap H₁ (Localization.AtPrime m))
        (g_loc m)
        (Algebra.linearMap H₁ H₂) r
    rw [hmap_eq]
    exact hbij_olivier
  exact @bijective_of_isLocalized_maximal H₁ H₁ H₂ _ _ _ _ _
    (fun m _ ↦ Localization.AtPrime m) _ _
    (fun m _ ↦ Algebra.linearMap H₁ (Localization.AtPrime m)) _
    (fun m _ ↦ Localization.AtPrime (hex_max m).choose) _ _
    g_loc (fun m _ ↦ hloc_n m)
    (Algebra.linearMap H₁ H₂)
    hbij_loc

end RingHom.IsHenselian

namespace HenselizationAlong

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
  let A := ∀ i, K i
  let T_R := HenselizationAlong CommRingCat.etale.{u} R A
  let T_S := HenselizationAlong CommRingCat.etale.{u} S A
  let Φ : T_R →+* T_S := mapRingHom CommRingCat.etale.{u} R A S
  have hΦ_we : Φ.WeaklyEtale := by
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
      refine (isHenselian_toBase S A).eq_of_comp_ind_eq
        (algebraMap R T_R) (ind_mem CommRingCat.etale.{u} R A) _ _ ?_ ?_
      · ext r
        change β (algebraMap T_R D (algebraMap R T_R r)) = Φ (algebraMap R T_R r)
        have h1 : algebraMap T_R D (algebraMap R T_R r) = algebraMap S D (algebraMap R S r) :=
          (IsScalarTower.algebraMap_apply R T_R D r).symm.trans
            (IsScalarTower.algebraMap_apply R S D r)
        rw [h1, mapRingHom_algebraMap]
        apply eSD.injective
        change eSD (eSD.symm (algebraMap D _ (algebraMap S D (algebraMap R S r)))) =
          mapRingHom CommRingCat.etale.{u} S A D (algebraMap S T_S (algebraMap R S r))
        rw [eSD.apply_symm_apply, mapRingHom_algebraMap]
      · refine RingHom.ext fun x ↦ ?_
        change toBase CommRingCat.etale.{u} S A (β (algebraMap T_R D x)) =
          toBase CommRingCat.etale.{u} S A (Φ x)
        have htoBase_β : toBase CommRingCat.etale.{u} S A (β (algebraMap T_R D x)) =
            fD (algebraMap T_R D x) := by
          have h1 : toBase CommRingCat.etale.{u} D A (eSD (β (algebraMap T_R D x))) =
              toBase CommRingCat.etale.{u} S A (β (algebraMap T_R D x)) :=
            toBase_map CommRingCat.etale.{u} S A D _
          rw [← h1]
          change toBase CommRingCat.etale.{u} D A (eSD (eSD.symm (algebraMap D _ _))) = _
          rw [eSD.apply_symm_apply]
          exact (toBase CommRingCat.etale.{u} D A).commutes _
        rw [htoBase_β, toBase_map]
        change fD (x ⊗ₜ[R] (1 : S)) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rw [← hcomp_eq]
    exact RingHom.WeaklyEtale.comp (RingHom.weaklyEtale_algebraMap_iff.mpr inferInstance) hβ_we
  exact (isHenselian_toBase R A).bijective_of_weaklyEtale (isHenselian_toBase S A) hΦ_we
    (toBase_comp_mapRingHom CommRingCat.etale.{u} R A S)

/-- **Stacks 097Z** (direct proof via `HenselizationAlong`): if `S` is a weakly étale `R`-algebra,
there exists a faithfully flat, ind-étale `S`-algebra `T` that is ind-étale over `R`. -/
@[stacks 097Z]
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
      ext r
      exact e.commutes r
    rw [← hcomp]
    exact RingHom.IndEtale.comp h2 h1
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end WeaklyEtaleFactorization

end HenselizationAlong

/-! ## Section 7: Special cases — local rings, Henselian local rings, and Henselian pairs -/

section SpecialCases

/-- Every local ring `R` is **Zariskian** along its residue map `R →+* κ(R)`. -/
theorem IsLocalRing.isZariskian_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    (IsLocalRing.residue R).IsZariskian := by
  intro C _ u hu v hv
  let q : Ideal C := RingHom.ker v
  haveI : q.IsPrime := RingHom.ker_isPrime v
  have hcomap : q.comap u = IsLocalRing.maximalIdeal R := by
    ext x
    change v (u x) = 0 ↔ x ∈ IsLocalRing.maximalIdeal R
    rw [← RingHom.comp_apply, hv, IsLocalRing.residue_eq_zero_iff]
  have hu_loc : u.IsLocalIso := hu
  have hbij_stalk : Function.Bijective (Localization.localRingHom (q.comap u) q u rfl) :=
    (RingHom.IsLocalIso.bijectiveOnStalks hu_loc) q
  let eLocR : R ≃+* Localization.AtPrime (q.comap u) :=
    (IsLocalization.atUnits R (q.comap u).primeCompl (S := Localization.AtPrime (q.comap u))
      (fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp (hcomap ▸ hx))).toRingEquiv
  let e : R ≃+* Localization.AtPrime q :=
    eLocR.trans (RingEquiv.ofBijective _ hbij_stalk)
  have he_apply : ∀ r : R, e r = algebraMap C (Localization.AtPrime q) (u r) := by
    intro r
    change Localization.localRingHom (q.comap u) q u rfl
      (algebraMap R (Localization.AtPrime (q.comap u)) r) = _
    exact Localization.localRingHom_to_map _ _ _ _ r
  let s : C →+* R := e.symm.toRingHom.comp (algebraMap C (Localization.AtPrime q))
  have hsu : s.comp u = RingHom.id R := by
    ext r
    change e.symm (algebraMap C (Localization.AtPrime q) (u r)) = r
    rw [← he_apply r, e.symm_apply_apply]
  have hres_s : (IsLocalRing.residue R).comp s = v := by
    let vLoc : Localization.AtPrime q →+* IsLocalRing.ResidueField R :=
      IsLocalization.lift (M := q.primeCompl) (g := v) (fun ⟨c, hc⟩ ↦
        isUnit_iff_ne_zero.mpr (by exact hc))
    have hvLoc_alg : ∀ c : C, vLoc (algebraMap C (Localization.AtPrime q) c) = v c :=
      fun c ↦ IsLocalization.lift_eq _ c
    have hvLoc_e : ∀ r : R, vLoc (e r) = IsLocalRing.residue R r := by
      intro r
      rw [he_apply r, hvLoc_alg, ← RingHom.comp_apply, hv]
    ext c
    change IsLocalRing.residue R (e.symm (algebraMap C (Localization.AtPrime q) c)) = v c
    rw [← hvLoc_e, e.apply_symm_apply, hvLoc_alg]
  exact ⟨s, hsu, hres_s⟩

/-- For a Henselian pair `(R, I)`, every standard étale `R`-algebra with a section over `R ⧸ I`
admits a section over `R` lifting it. -/
theorem HenselianRing.exists_retraction_of_standardEtale {R : Type u} [CommRing R] {I : Ideal R}
    [HenselianRing R I] (P : StandardEtalePair R)
    (v : P.Ring →ₐ[R] R ⧸ I) :
    ∃ s : P.Ring →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp s = v := by
  have hx : P.HasMap (v P.X) := P.hasMap_X.map v
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (I := I) (v P.X)
  have key : ∀ (x : R) (q : Polynomial R),
      Polynomial.aeval (Ideal.Quotient.mk I x) q = Ideal.Quotient.mk I (q.eval x) := fun x q ↦
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x q
  have hf0 : P.f.eval a₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← key, ha₀]
    exact hx.1
  have hf' : IsUnit (Ideal.Quotient.mk I (P.f.derivative.eval a₀)) := by
    rw [← key, ha₀]
    exact hx.isUnit_derivative_f
  obtain ⟨a, hroot, hsub⟩ := HenselianRing.is_henselian P.f P.monic_f a₀ hf0 hf'
  have hmk : Ideal.Quotient.mk I a = v P.X := by
    rw [← ha₀, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hsub
  have ha : P.HasMap a := by
    refine ⟨?_, ?_⟩
    · rwa [show Polynomial.aeval a P.f = P.f.eval a from
        congrFun (Polynomial.coe_aeval_eq_eval a) _]
    · rw [show Polynomial.aeval a P.g = P.g.eval a from
        congrFun (Polynomial.coe_aeval_eq_eval a) _]
      have hloc : IsLocalHom (Ideal.Quotient.mk I) :=
        isLocalHom_of_le_jacobson_bot I HenselianRing.jac
      refine hloc.map_nonunit _ ?_
      rw [← key a P.g, hmk]
      exact hx.2
  refine ⟨P.lift a ha, ?_⟩
  refine P.hom_ext ?_
  change Ideal.Quotient.mk I (P.lift a ha P.X) = v P.X
  rw [P.lift_X, hmk]

/-- **Henselian local rings as a special case**: a local ring `R` is Henselian if and only if
its residue map `IsLocalRing.residue R : R →+* IsLocalRing.ResidueField R` is Henselian. -/
theorem HenselianLocalRing.iff_isHenselian_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    HenselianLocalRing R ↔ (IsLocalRing.residue R).IsHenselian := by
  constructor
  · intro _ C _ u hu v hv
    letI : Algebra R C := u.toAlgebra
    haveI : Algebra.Etale R C := hu
    let q : Ideal C := RingHom.ker v
    haveI : q.IsPrime := RingHom.ker_isPrime v
    haveI : Algebra.IsEtaleAt R q :=
      inferInstanceAs (Algebra.FormallyEtale R (Localization q.primeCompl))
    obtain ⟨h, hhq, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q
    have hu_pow : ∀ y : Submonoid.powers h, IsUnit (v y) := by
      rintro ⟨y, n, rfl⟩
      rw [map_pow]
      refine IsUnit.pow _ (isUnit_iff_ne_zero.mpr fun e ↦ hhq (RingHom.mem_ker.mpr e))
    let vAlg : C →ₐ[R] IsLocalRing.ResidueField R :=
      { toRingHom := v, commutes' := fun r ↦ RingHom.congr_fun hv r }
    let vLoc : Localization.Away h →ₐ[R] IsLocalRing.ResidueField R :=
      IsLocalization.liftAlgHom (M := Submonoid.powers h) (f := vAlg) hu_pow
    obtain ⟨Pres⟩ := hstd.nonempty_standardEtalePresentation
    obtain ⟨s₀, hs₀⟩ := HenselianRing.exists_retraction_of_standardEtale Pres.P
      (vLoc.comp Pres.equivRing.symm.toAlgHom)
    let σ : C →ₐ[R] R :=
      (s₀.comp Pres.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom R C (Localization.Away h))
    refine ⟨σ.toRingHom, σ.comp_algebraMap, ?_⟩
    ext c
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
      (s₀ (Pres.equivRing (algebraMap C (Localization.Away h) c))) = v c
    have hstep := AlgHom.congr_fun hs₀ (Pres.equivRing (algebraMap C (Localization.Away h) c))
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
      (s₀ (Pres.equivRing (algebraMap C (Localization.Away h) c))) =
      vLoc (Pres.equivRing.symm (Pres.equivRing (algebraMap C (Localization.Away h) c))) at hstep
    rw [Pres.equivRing.symm_apply_apply] at hstep
    exact hstep.trans (IsLocalization.lift_eq hu_pow c)
  · intro h
    haveI : HenselianRing R (IsLocalRing.maximalIdeal R) := h.henselianRing_of_quotient
    exact HenselianLocalRing.mk fun f hf a₀ hmem hunit ↦
      HenselianRing.is_henselian f hf a₀ hmem (hunit.map _)

/-- Any ring homomorphism `k →+* K` from a separably closed field `k` to a field `K` is
Henselian. -/
theorem Field.isHenselian_of_isSepClosed {k K : Type u} [Field k] [IsSepClosed k] [Field K]
    (f : k →+* K) : f.IsHenselian := by
  classical
  intro C _ u hu v hv
  letI : Algebra k C := u.toAlgebra
  letI : Algebra k K := f.toAlgebra
  haveI : Algebra.Etale k C := hu
  let vAlg : C →ₐ[k] K :=
    { toRingHom := v
      commutes' := fun x ↦ RingHom.congr_fun hv x }
  have hmem : ∀ c : C, ∃ x : k, f x = v c := by
    intro c
    have hsep : IsSeparable k (v c) :=
      IsSeparable.of_algHom_etale_to_isLocalRing k C K vAlg c
    have hirr : Irreducible (minpoly k (v c)) := minpoly.irreducible hsep.isIntegral
    have hsplit : (minpoly k (v c)).Splits := IsSepClosed.splits_of_separable _ hsep
    obtain ⟨x, hx⟩ := hsplit.exists_eval_eq_zero (by
      have hpos : 0 < (minpoly k (v c)).natDegree := minpoly.natDegree_pos hsep.isIntegral
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hsep.isIntegral)]
      exact_mod_cast hpos.ne')
    have hdvd : Polynomial.X - Polynomial.C x ∣ minpoly k (v c) :=
      Polynomial.dvd_iff_isRoot.mpr hx
    have hassoc : Associated (Polynomial.X - Polynomial.C x) (minpoly k (v c)) :=
      ((hirr.dvd_iff.mp hdvd).resolve_left (Polynomial.irreducible_X_sub_C x).not_isUnit).symm
    have heq : Polynomial.X - Polynomial.C x = minpoly k (v c) :=
      Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C x)
        (minpoly.monic hsep.isIntegral) hassoc
    have h0 : Polynomial.aeval (v c) (Polynomial.X - Polynomial.C x) = 0 := by
      rw [heq]; exact minpoly.aeval k (v c)
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
    exact ⟨x, h0.symm⟩
  let sFun : C → k := fun c ↦ (hmem c).choose
  have hs_spec : ∀ c : C, f (sFun c) = v c := fun c ↦ (hmem c).choose_spec
  let s : C →+* k :=
    { toFun := sFun
      map_one' := f.injective (by rw [hs_spec, map_one, map_one])
      map_mul' := fun a b ↦ f.injective (by rw [map_mul, hs_spec, hs_spec, hs_spec, map_mul])
      map_zero' := f.injective (by rw [hs_spec, map_zero, map_zero])
      map_add' := fun a b ↦ f.injective (by rw [map_add, hs_spec, hs_spec, hs_spec, map_add]) }
  refine ⟨s, ?_, ?_⟩
  · ext x
    apply f.injective
    change f (sFun (u x)) = f x
    rw [hs_spec, ← RingHom.comp_apply, hv]
  · ext c
    exact hs_spec c

/-- **Strictly Henselian local rings as a special case**: a local ring `R` is strictly Henselian
if and only if `algebraMap R (AlgebraicClosure (IsLocalRing.ResidueField R))` is Henselian. -/
theorem IsStrictlyHenselianLocalRing.iff_isHenselian_algebraicClosure
    (R : Type u) [CommRing R] [IsLocalRing R] :
    IsStrictlyHenselianLocalRing R ↔
      (algebraMap R (AlgebraicClosure (IsLocalRing.ResidueField R))).IsHenselian := by
  constructor
  · intro _
    have hfac : algebraMap R (AlgebraicClosure (IsLocalRing.ResidueField R)) =
        (algebraMap (IsLocalRing.ResidueField R)
          (AlgebraicClosure (IsLocalRing.ResidueField R))).comp (IsLocalRing.residue R) := by
      ext r
      exact IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) _ r
    rw [hfac]
    exact (Field.isHenselian_of_isSepClosed _).comp
      ((HenselianLocalRing.iff_isHenselian_residue R).mp inferInstance)
  · intro h
    let K := AlgebraicClosure (IsLocalRing.ResidueField R)
    let ePi : K ≃+* (PUnit.{u + 1} → K) :=
      { toFun := fun x _ ↦ x
        invFun := fun g ↦ g PUnit.unit
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ by ext ⟨⟩; rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hπ : (ePi.toRingHom.comp (algebraMap R K)).IsHenselian := h.of_ringEquiv_comp ePi
    haveI : IsWStrictlyLocalRing R := hπ.isWStrictlyLocalRing
    haveI : IsStrictlyHenselianLocalRing (Localization.AtPrime (IsLocalRing.maximalIdeal R)) :=
      IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization (IsLocalRing.maximalIdeal R)
    let eLoc : Localization.AtPrime (IsLocalRing.maximalIdeal R) ≃+* R :=
      (IsLocalization.atUnits R (IsLocalRing.maximalIdeal R).primeCompl
        (S := Localization.AtPrime (IsLocalRing.maximalIdeal R))
        (fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx)).toRingEquiv.symm
    exact IsStrictlyHenselianLocalRing.of_ringEquiv eLoc

/-- **Coprime factorization lifting along any Henselian ring homomorphism**: if `f : R →+* A`
is Henselian, then any coprime factorization `p.map f = g * h` of a monic polynomial `p : R[X]`
into monic polynomials `g, h : A[X]` lifts uniquely to a coprime factorization `p = p₁ * p₂`
in `R[X]`. -/
theorem RingHom.IsHenselian.existsUnique_monic_mul_of_map_eq_mul
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (hf : f.IsHenselian)
    {p : Polynomial R} (hp : p.Monic) {g h : Polynomial A}
    (hg : g.Monic) (hh : h.Monic) (hmul : p.map f = g * h) (hco : IsCoprime g h) :
    ∃! pair : Polynomial R × Polynomial R,
      pair.1.Monic ∧ pair.2.Monic ∧ p = pair.1 * pair.2 ∧
        IsCoprime pair.1 pair.2 ∧ pair.1.map f = g ∧ pair.2.map f = h := by
  by_cases hA : Subsingleton A
  · have hker : (1 : R) ∈ RingHom.ker f := by
      rw [RingHom.mem_ker]
      exact Subsingleton.elim _ _
    have hjac : (1 : R) ∈ Ideal.jacobson (⊥ : Ideal R) :=
      hf.isZariskian.ker_le_jacobson hker
    have hunit : IsUnit (1 - 1 : R) := by
      simpa using Ideal.mem_jacobson_bot.mp hjac (-1)
    have h01 : (0 : R) = 1 := by
      rw [sub_self] at hunit
      exact isUnit_zero_iff.mp hunit
    haveI : Subsingleton R := subsingleton_of_zero_eq_one h01
    refine ⟨(0, 0), ⟨Polynomial.monic_of_subsingleton _, Polynomial.monic_of_subsingleton _,
      Subsingleton.elim _ _, ⟨0, 0, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
  haveI : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  letI : Algebra R A := f.toAlgebra
  have hdeg : p.natDegree = g.natDegree + h.natDegree := by
    have := congrArg Polynomial.natDegree hmul
    rwa [hp.natDegree_map, hg.natDegree_mul hh] at this
  let pM : Polynomial.MonicDegreeEq R p.natDegree := Polynomial.MonicDegreeEq.mk p hp rfl
  let gM : Polynomial.MonicDegreeEq A g.natDegree := Polynomial.MonicDegreeEq.mk g hg rfl
  let hM : Polynomial.MonicDegreeEq A h.natDegree := Polynomial.MonicDegreeEq.mk h hh rfl
  let U := Polynomial.UniversalCoprimeFactorizationRing g.natDegree h.natDegree hdeg pM
  let v : U →ₐ[R] A :=
    (Polynomial.UniversalCoprimeFactorizationRing.homEquiv A g.natDegree h.natDegree hdeg pM).symm
      ⟨(gM, hM), hmul.symm, hco⟩
  have hU : CommRingCat.etale.{u} (CommRingCat.ofHom (algebraMap R U)) := by
    change (algebraMap R U).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  obtain ⟨s, ⟨hs1, hs2⟩, hs_uniq⟩ := hf.existsUnique_retraction_of_mem (algebraMap R U) hU
    v.toRingHom v.comp_algebraMap
  let sAlg : U →ₐ[R] R := { toRingHom := s, commutes' := fun r ↦ RingHom.congr_fun hs1 r }
  let res := Polynomial.UniversalCoprimeFactorizationRing.homEquiv R
    g.natDegree h.natDegree hdeg pM sAlg
  have hmap : (Polynomial.UniversalCoprimeFactorizationRing.homEquiv A
      g.natDegree h.natDegree hdeg pM ((Algebra.ofId R A).comp sAlg)) =
      ⟨(gM, hM), hmul.symm, hco⟩ := by
    have hcomp : (Algebra.ofId R A).comp sAlg = v := AlgHom.coe_ringHom_injective hs2
    rw [hcomp]
    exact Equiv.apply_symm_apply _ _
  have hmap1 : res.1.1.1.map f = g := by
    have h1 := congrArg (fun x ↦ x.1.1.1) hmap
    simpa [res, Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_fst] using h1
  have hmap2 : res.1.2.1.map f = h := by
    have h2 := congrArg (fun x ↦ x.1.2.1) hmap
    simpa [res, Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_snd] using h2
  have hres_mul : p = res.1.1.1 * res.1.2.1 := by
    have h := res.2.1
    simpa [pM] using h.symm
  refine ⟨(res.1.1.1, res.1.2.1),
    ⟨res.1.1.monic, res.1.2.monic, hres_mul, res.2.2, hmap1, hmap2⟩, ?_⟩
  rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂, hp_eq, hp_co, hp₁_map, hp₂_map⟩
  have hd₁ : p₁.natDegree = g.natDegree := by
    rw [← hp₁.natDegree_map f, hp₁_map]
  have hd₂ : p₂.natDegree = h.natDegree := by
    rw [← hp₂.natDegree_map f, hp₂_map]
  let p₁M : Polynomial.MonicDegreeEq R g.natDegree := Polynomial.MonicDegreeEq.mk p₁ hp₁ hd₁
  let p₂M : Polynomial.MonicDegreeEq R h.natDegree := Polynomial.MonicDegreeEq.mk p₂ hp₂ hd₂
  have hp_eq' : p₁M.1 * p₂M.1 = pM.1.map (algebraMap R R) := by
    simpa [p₁M, p₂M, pM] using hp_eq.symm
  let tData : { x : Polynomial.MonicDegreeEq R g.natDegree × Polynomial.MonicDegreeEq R h.natDegree
      // x.1.1 * x.2.1 = pM.1.map (algebraMap R R) ∧ IsCoprime x.1.1 x.2.1 } :=
    ⟨(p₁M, p₂M), hp_eq', hp_co⟩
  let tAlg : U →ₐ[R] R :=
    (Polynomial.UniversalCoprimeFactorizationRing.homEquiv R
      g.natDegree h.natDegree hdeg pM).symm tData
  have ht_comp : (Algebra.ofId R A).comp tAlg = v := by
    apply (Polynomial.UniversalCoprimeFactorizationRing.homEquiv A
      g.natDegree h.natDegree hdeg pM).injective
    rw [Equiv.apply_symm_apply]
    ext1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have h1 := congrArg Subtype.val
        (Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_fst
          (m := g.natDegree) (k := h.natDegree) (hn := hdeg) (p := pM)
          (f := tAlg) (g := Algebra.ofId R A))
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans hp₁_map
    · have h2 := congrArg Subtype.val
        (Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_snd
          (m := g.natDegree) (k := h.natDegree) (hn := hdeg) (p := pM)
          (f := tAlg) (g := Algebra.ofId R A))
      rw [Equiv.apply_symm_apply] at h2
      exact h2.trans hp₂_map
  have ht_eq : tAlg.toRingHom = s :=
    hs_uniq tAlg.toRingHom ⟨tAlg.comp_algebraMap, congrArg AlgHom.toRingHom ht_comp⟩
  have htAlg_eq : tAlg = sAlg := AlgHom.coe_ringHom_injective ht_eq
  have heq_res : tData = res := (Equiv.symm_apply_eq _).mp htAlg_eq
  exact Prod.ext (congrArg (fun x ↦ x.1.1.1) heq_res) (congrArg (fun x ↦ x.1.2.1) heq_res)

end SpecialCases

/-! ## Section 8: Categorical bridge — Kan extensions and orthogonal factorization systems -/

section CategoricalBridge

variable (P : MorphismProperty CommRingCat.{u}) [HenselizationAlong.GoodProperty P]

/-- Every `HenselizationAlong.GoodProperty P` on `CommRingCat` satisfies the general categorical
`MorphismProperty.HasHenselization.{u} P`. -/
instance : MorphismProperty.HasHenselization.{u} P where
  respectsIso := HenselizationAlong.GoodProperty.respectsIso
  codiag_mem := HenselizationAlong.GoodProperty.codiag_mem
  essentiallySmall_under := HenselizationAlong.GoodProperty.essentiallySmall_under

/-- `f.IsHenselianAlong P` is equivalent to the categorical right lifting property
`P.rlp (CommRingCat.ofHom f)`. -/
theorem RingHom.isHenselianAlong_iff_rlp {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) :
    f.IsHenselianAlong P ↔ P.rlp (CommRingCat.ofHom f) := by
  rw [MorphismProperty.rlp_iff_exists_retraction]
  constructor
  · intro hf Z u hu v hv
    obtain ⟨s, hs1, hs2⟩ := hf u.hom hu v.hom (congrArg CommRingCat.Hom.hom hv)
    exact ⟨CommRingCat.ofHom s, CommRingCat.hom_ext hs1, CommRingCat.hom_ext hs2⟩
  · intro hf C _ u hu v hv
    obtain ⟨s, hs1, hs2⟩ := hf (CommRingCat.ofHom u) hu (CommRingCat.ofHom v)
      (CommRingCat.hom_ext hv)
    exact ⟨s.hom, congrArg CommRingCat.Hom.hom hs1, congrArg CommRingCat.Hom.hom hs2⟩

/-- `HenselizationAlong P R A` is canonically isomorphic in `CommRingCat` to the pointwise
left Kan extension (density comonad) object
`MorphismProperty.henselizationObj.{u} P (CommRingCat.ofHom (algebraMap R A))`. -/
noncomputable def HenselizationAlong.isoHenselizationObj
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    CommRingCat.of (HenselizationAlong P R A) ≅
      MorphismProperty.henselizationObj.{u} P (CommRingCat.ofHom (algebraMap R A)) := by
  let f : CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  have hρ : (MorphismProperty.henselizationRight.{u} P f).hom.IsHenselianAlong P :=
    (RingHom.isHenselianAlong_iff_rlp P _).mpr (MorphismProperty.rlp_henselizationRight P f)
  have htoBase : P.rlp (CommRingCat.ofHom (HenselizationAlong.toBase P R A).toRingHom) :=
    (RingHom.isHenselianAlong_iff_rlp P _).mp (HenselizationAlong.isHenselianAlong_toBase P R A)
  let hφ := HenselizationAlong.existsUnique_lift P R A
    (MorphismProperty.henselizationLeft.{u} P f).hom
    (MorphismProperty.henselizationRight.{u} P f).hom hρ
    (congrArg CommRingCat.Hom.hom (MorphismProperty.henselizationLeft_comp_right P f))
  let φ := hφ.choose
  have hφ1 : φ.comp (algebraMap R (HenselizationAlong P R A)) =
      (MorphismProperty.henselizationLeft.{u} P f).hom := hφ.choose_spec.1.1
  have hφ2 : (MorphismProperty.henselizationRight.{u} P f).hom.comp φ =
      (HenselizationAlong.toBase P R A).toRingHom := hφ.choose_spec.1.2
  let hψ := MorphismProperty.existsUnique_lift_over P f
    (CommRingCat.ofHom (algebraMap R (HenselizationAlong P R A)))
    (CommRingCat.ofHom (HenselizationAlong.toBase P R A).toRingHom) htoBase
    (CommRingCat.hom_ext (HenselizationAlong.toBase P R A).comp_algebraMap)
  let ψ := hψ.choose
  have hψ1 : MorphismProperty.henselizationLeft.{u} P f ≫ ψ =
      CommRingCat.ofHom (algebraMap R (HenselizationAlong P R A)) := hψ.choose_spec.1.1
  have hψ2 : ψ ≫ CommRingCat.ofHom (HenselizationAlong.toBase P R A).toRingHom =
      MorphismProperty.henselizationRight.{u} P f := hψ.choose_spec.1.2
  have hhom : CommRingCat.ofHom φ ≫ ψ = 𝟙 _ := by
    refine MorphismProperty.eq_of_comp_ind_eq_of_rlp htoBase (HenselizationAlong.ind_mem P R A)
      ?_ ?_
    · rw [← Category.assoc]
      have h1 : CommRingCat.ofHom (algebraMap R (HenselizationAlong P R A)) ≫
          CommRingCat.ofHom φ = MorphismProperty.henselizationLeft.{u} P f :=
        CommRingCat.hom_ext hφ1
      rw [h1, hψ1, Category.comp_id]
    · rw [Category.assoc, hψ2, Category.id_comp]
      exact CommRingCat.hom_ext hφ2
  have hinv : ψ ≫ CommRingCat.ofHom φ = 𝟙 _ := by
    refine MorphismProperty.eq_of_comp_ind_eq_of_rlp
      (MorphismProperty.rlp_henselizationRight P f)
      (MorphismProperty.ind_henselizationLeft P f) ?_ ?_
    · rw [← Category.assoc, hψ1, Category.comp_id]
      exact CommRingCat.hom_ext hφ1
    · have h2 : CommRingCat.ofHom φ ≫ MorphismProperty.henselizationRight.{u} P f =
          CommRingCat.ofHom (HenselizationAlong.toBase P R A).toRingHom :=
        CommRingCat.hom_ext hφ2
      rw [Category.assoc, h2, hψ2, Category.id_comp]
  exact ⟨CommRingCat.ofHom φ, ψ, hhom, hinv⟩

/-- `(ind-étale, Henselian)` is a weak (in fact orthogonal) factorization system on
`CommRingCat`. -/
instance : MorphismProperty.IsWeakFactorizationSystem
    (MorphismProperty.ind.{u} CommRingCat.etale.{u}) CommRingCat.etale.{u}.rlp :=
  inferInstance

/-- `(ind-Zariski, Zariskian)` is a weak (in fact orthogonal) factorization system on
`CommRingCat`. -/
instance : MorphismProperty.IsWeakFactorizationSystem
    (MorphismProperty.ind.{u} CommRingCat.isLocalIso.{u}) CommRingCat.isLocalIso.{u}.rlp :=
  inferInstance

end CategoricalBridge

end
