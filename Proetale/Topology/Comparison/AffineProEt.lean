/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Definitions
import Mathlib.AlgebraicGeometry.Sites.Small
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Proetale.Algebra.WeaklyEtaleIndEtale
import Proetale.Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Proetale.Mathlib.CategoryTheory.Sites.Pullback
import Proetale.Morphisms.ProAffineEtale
import Proetale.Topology.Coherent.Affine
import Proetale.Topology.ProSite
import Proetale.Topology.Proetale.Sheafification

/-!
# Affine pro-étale site

In this file we study the small affine pro-étale site of a scheme `S`: its objects
are affine schemes `X` that can be written as `X = limᵢ Xᵢ` where `Xᵢ` is an
affine étale `S`-scheme.

The dense embedding `(toProEt S).IsCoverDense (ProEt.topology S)` relies on the commutative
algebra factorization theorem `RingHom.WeaklyEtale.exists_indEtale_comp`. All remaining
structural results (pullbacks, Zariski topology, disjoint-union factorization, Bhatt–Scholze
Lemma 4.2.4, and generation by `minimalPrecoverage`) are instantiated from the general
affine pro-`P` site theory in `Proetale/Topology/ProSite.lean`.
-/

universe u

open CategoryTheory MorphismProperty Limits

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The pro-étale affine site is the full subcategory of the pro-étale site where every
object can be written as a cofiltered limit of affine étale schemes over `S`. -/
def AffineProEt (S : Scheme.{u}) : Type (u + 1) :=
  proAffineEtale.Over ⊤ S

abbrev AffineProEt.ofEtale {S : Scheme.{u}} {X : Scheme.{u}} [IsAffine X] (f : X ⟶ S)
    [Etale f] :
    S.AffineProEt :=
  .mk _ f (.of_isAffine _)

variable (S : Scheme.{u})
variable (A : Type*) [Category A]

noncomputable instance : Category S.AffineProEt :=
  inferInstanceAs <| Category <| proAffineEtale.Over ⊤ S

namespace AffineProEt

variable {S}

@[simps!]
def mk {X : Scheme.{u}} (f : X ⟶ S) (hf : proAffineEtale f) : S.AffineProEt :=
  MorphismProperty.Over.mk _ _ hf

lemma proAffineEtale_hom {X Y : S.AffineProEt} (f : X ⟶ Y) : proAffineEtale f.left :=
  MorphismProperty.of_postcomp _ _ Y.hom Y.prop <| by simpa using X.prop

instance {X Y : S.AffineProEt} (f : X ⟶ Y) : WeaklyEtale f.left :=
  proAffineEtale_le_weaklyEtale _ (proAffineEtale_hom f)

instance (X : S.AffineProEt) : IsAffine X.left :=
  X.prop.isAffine

/-- The inclusion of the affine pro-étale site into the pro-étale site. -/
@[simps! map]
def toProEt (S : Scheme.{u}) : S.AffineProEt ⥤ S.ProEt :=
  MorphismProperty.Over.changeProp _ proAffineEtale_le_weaklyEtale le_rfl

@[simp]
lemma toProEt_obj_left (X : S.AffineProEt) : ((toProEt S).obj X).left = X.left := rfl

@[simp]
lemma toProEt_obj_hom (X : S.AffineProEt) : ((toProEt S).obj X).hom = X.hom := rfl

instance : (toProEt S).Full :=
  inferInstanceAs <| (MorphismProperty.Over.changeProp _ proAffineEtale_le_weaklyEtale _).Full

instance : (toProEt S).Faithful :=
  inferInstanceAs <|
    (MorphismProperty.Over.changeProp _ proAffineEtale_le_weaklyEtale le_rfl).Faithful

/-- The affine pro-étale site has pullbacks, computed as in `Over S`. -/
instance : HasPullbacks (AffineProEt S) :=
  AffinePro.hasPullbacks @Etale S

set_option backward.isDefEq.respectTransparency false in
/-- The affine pro-étale site embeds densely in the pro-étale site. The key ingredient
of the proof is the commutative algebra lemma `RingHom.WeaklyEtale.exists_indEtale_comp`. -/
instance isCoverDense_toProEt : (toProEt S).IsCoverDense (ProEt.topology S) := by
  wlog hS : ∃ R, S = Spec R generalizing S
  · let X (i : S.affineCover.I₀) : S.AffineProEt := .ofEtale (S.affineCover.f i)
    let f (i : S.affineCover.I₀) : (toProEt S).obj (X i) ⟶ .mk (𝟙 S) :=
      Over.homMk (S.affineCover.f i)
    refine .of_coversTop _ _ (fun i : S.affineCover.I₀ ↦ X i) ?_ ?_
    · rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ (.mk (𝟙 S))]
      · refine GrothendieckTopology.superset_covering
          (S := Sieve.ofArrows _ f) _ ?_ ?_
        · rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
          intro i
          exact (Sieve.mem_ofObjects_iff ..).mpr ⟨i, ⟨𝟙 _⟩⟩
        · apply Precoverage.generate_mem_toGrothendieck
          simp only [ProEt.precoverage, Precoverage.mem_comap_iff, Functor.comp_obj,
            Over.forget_obj, Presieve.map_ofArrows,
            Functor.comp_map, ProEt.forget_map, Over.forget_map]
          apply zariskiPrecoverage_le_propQCPrecoverage
          exact S.affineCover.mem₀
      · apply MorphismProperty.Over.mkIdTerminal
    · intro i
      have h1 : inverseImage (@WeaklyEtale)
          (MorphismProperty.Over.forget @WeaklyEtale ⊤ S ⋙ CategoryTheory.Over.forget S) = ⊤ := by
        rw [eq_top_iff]
        intro X Y f _
        simp only [inverseImage_iff, Functor.comp_obj, Comma.forget_obj, Over.forget_obj,
          Functor.comp_map, Comma.forget_map, Over.forget_map]
        infer_instance
      have h2 : proAffineEtale.inverseImage
          (MorphismProperty.Over.forget proAffineEtale ⊤ S ⋙ CategoryTheory.Over.forget S) = ⊤ := by
        rw [eq_top_iff]
        intro X Y f _
        exact proAffineEtale_hom _
      let eL : Over (X i) ≌ (X i).left.AffineProEt :=
        (CategoryTheory.MorphismProperty.Comma.equivOfEqTop _ _ h2).symm.trans
          (MorphismProperty.Over.iteratedSliceEquiv _)
      let eR : (X i).left.ProEt ≌ Over ((toProEt S).obj (X i)) :=
        (MorphismProperty.Over.iteratedSliceEquiv <| (toProEt S).obj (X i)).symm.trans
            (CategoryTheory.MorphismProperty.Comma.equivOfEqTop _ _ h1)
      let e : Over.post (X := X i) (toProEt S) ≅
          (eL.functor ⋙ (toProEt <| (X i).left)) ⋙ eR.functor := by
        refine NatIso.ofComponents ?_ ?_
        · intro A
          refine Over.isoMk ?_ ?_
          · exact MorphismProperty.Over.isoMk (Iso.refl _)
              (by dsimp [eL, eR]; simp only [Category.id_comp]; exact MorphismProperty.Over.w A.hom)
          · cat_disch
        · cat_disch
      rw [CategoryTheory.Functor.IsCoverDense.iff_of_natIso e]
      rw [CategoryTheory.Functor.IsCoverDense.comp_iff_of_isCoverDense]
      rw [CategoryTheory.Functor.IsCoverDense.comp_iff_of_isEquivalence]
      have heq : eR.functor.inducedTopology
          ((ProEt.topology S).over ((toProEt S).obj ((fun i ↦ X i) i))) =
            ProEt.topology _ := by
        have htop (T : Scheme.{u}) :
            ProEt.topology T = (ProEt.forget T).restrictedTopology (proetaleTopology.over T) :=
          MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology
            _ proetalePrecoverage_le_precoverage_weaklyEtale
        rw [htop S, htop (X i).left]
        dsimp
        ext U R
        simp only [Functor.mem_inducedTopology_iff_of_isCoverDense,
          GrothendieckTopology.mem_over_iff,
          Functor.mem_restrictedTopology_iff, Sieve.overEquiv]
        change Sieve.functorPushforward (Over.forget S)
            (Sieve.functorPushforward (ProEt.forget S)
              (Sieve.functorPushforward (Over.forget ((toProEt S).obj (X i)))
                (Sieve.functorPushforward eR.functor R))) ∈ _ ↔
          Sieve.functorPushforward (Over.forget (X i).left)
            (Sieve.functorPushforward (ProEt.forget (X i).left) R) ∈ _
        simp only [← Sieve.functorPushforward_comp]
        rfl
      rw [heq]
      exact this ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hS
  constructor
  intro U
  wlog hU : ∃ (S : CommRingCat.{u}) (g : Spec S ⟶ Spec R) (_ : WeaklyEtale g),
      U = .mk g generalizing U
  · let X (i : U.left.affineCover.I₀) : (Spec R).ProEt := .mk (U.left.affineCover.f i ≫ U.hom)
    let f (i : U.left.affineCover.I₀) : X i ⟶ U := Over.homMk (U.left.affineCover.f i) rfl
    have H (i) := this (X i) ⟨_, U.left.affineCover.f i ≫ U.hom, _, rfl⟩
    refine GrothendieckTopology.transitive_of_presieve (.ofArrows _ f) ?_ _ ?_
    · apply Precoverage.generate_mem_toGrothendieck
      apply zariskiPrecoverage_le_propQCPrecoverage
      simp only [Functor.comp_obj, Over.forget_obj, Presieve.map_ofArrows,
        Functor.comp_map, ProEt.forget_map, Over.forget_map]
      exact U.left.affineCover.mem₀
    · intro Y g ⟨i⟩
      refine GrothendieckTopology.superset_covering _ ?_ (H i)
      exact Sieve.le_pullback_coverByImage (toProEt (Spec R)) (f i)
  obtain ⟨S, g, hg, rfl⟩ := hU
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  simp only [WeaklyEtale.Spec_iff] at hg
  obtain ⟨T, _, g, h₁, h₂, h₃⟩ := hg.exists_indEtale_comp
  let U : AffineProEt (Spec R) := mk (Spec.map (CommRingCat.ofHom g) ≫ Spec.map φ) <| by
    rwa [← Spec.map_comp, proAffineEtale_Spec_iff]
  let g' : (toProEt _).obj U ⟶ ProEt.mk (Spec.map φ) :=
    Over.homMk (Spec.map <| CommRingCat.ofHom g) rfl
  have : IsAffine U.left := by dsimp [U]; infer_instance
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective] at h₂
  have : Surjective (Over.Hom.left (Comma.Hom.hom g')) := by
    dsimp [g']
    constructor
    exact h₂.right
  have : QuasiCompact (Over.Hom.left (Comma.Hom.hom g')) := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom g))
    infer_instance
  refine GrothendieckTopology.superset_covering (S := .generate <| .singleton g') _ ?_ ?_
  · rw [Sieve.generate_le_iff]
    intro _ _ ⟨⟩
    apply Presieve.in_coverByImage
  · apply Precoverage.generate_mem_toGrothendieck
    rw [ProEt.precoverage]
    simp only [Precoverage.mem_comap_iff, Functor.comp_obj, Over.forget_obj,
      Presieve.map_singleton, Functor.comp_map, ProEt.forget_map,
      Over.forget_map]
    apply Hom.singleton_mem_propQCPrecoverage
    change WeaklyEtale (Spec.map (CommRingCat.ofHom g))
    rw [WeaklyEtale.Spec_iff]
    exact h₁.weaklyEtale

/-- The forgetful functor from the affine pro-étale site to `Over S` creates pullbacks,
since `proAffineEtale` structure maps are closed under cospan limits in `Over S`. -/
noncomputable instance : CreatesLimitsOfShape WalkingCospan
    (MorphismProperty.Over.forget proAffineEtale ⊤ S) :=
  AffinePro.createsLimitsOfShape_walkingCospan_forget @Etale S

instance : PreservesLimitsOfShape WalkingCospan (toProEt S) :=
  have : PreservesLimitsOfShape WalkingCospan (toProEt S ⋙ ProEt.forget S) :=
    inferInstanceAs <| PreservesLimitsOfShape WalkingCospan
      (MorphismProperty.Over.forget proAffineEtale ⊤ S)
  preservesLimitsOfShape_of_reflects_of_preserves (toProEt S) (ProEt.forget S)

variable (S) in
/-- The Zariski precoverage on the affine pro-étale site. -/
noncomputable abbrev zariskiPrecoverage : Precoverage (AffineProEt S) :=
  AffinePro.zariskiPrecoverage @Etale S

instance : (zariskiPrecoverage S).IsStableUnderBaseChange :=
  AffinePro.isStableUnderBaseChange_zariskiPrecoverage @Etale S

/-- If a sieve on `(toProEt S).obj X` is a covering sieve for the Zariski topology on the
pro-étale site, it contains, for every point `x` of `X`, a basic open immersion of `X`
whose image contains `x` and which lies in the affine pro-étale site. -/
lemma exists_basicOpen_mem_of_mem_zariskiTopology {X : S.AffineProEt}
    {T : Sieve ((toProEt S).obj X)}
    (hT : T ∈ ProEt.zariskiTopology S ((toProEt S).obj X)) :
    ∃ (Z : X.left → S.AffineProEt) (ι : ∀ x, Z x ⟶ X),
      (∀ x, IsOpenImmersion (ι x).left) ∧ (∀ x, x ∈ Set.range (ι x).left.base) ∧
      (∀ x, T ((toProEt S).map (ι x))) :=
  AffinePro.exists_basicOpen_mem_of_mem_zariskiTopology @Etale S proAffineEtale_le_weaklyEtale hT

instance : (toProEt S).LocallyCoverDense (ProEt.zariskiTopology S) :=
  AffinePro.locallyCoverDense_zariski @Etale S proAffineEtale_le_weaklyEtale

variable (S)

noncomputable def topology : GrothendieckTopology S.AffineProEt :=
  (toProEt S).inducedTopology (ProEt.topology S)

noncomputable def zariskiTopology : GrothendieckTopology S.AffineProEt :=
  (toProEt S).restrictedTopology (ProEt.zariskiTopology S)

lemma zariskiTopology_eq_toGrothendieck_zariskiPrecoverage :
    zariskiTopology S = (zariskiPrecoverage S).toGrothendieck :=
  AffinePro.restrictedTopology_zariski_eq_zariskiTopology @Etale S proAffineEtale_le_weaklyEtale

instance : (toProEt S).IsContinuous (topology S) (ProEt.topology S) := by
  dsimp [topology]
  infer_instance

instance : (toProEt S).IsDenseSubsite (topology S) (ProEt.topology S) where
  functorPushforward_mem_iff := by
    intro X R
    exact (Functor.mem_inducedTopology_iff_of_isCoverDense (toProEt S) (ProEt.topology S) R).symm

/-- Restriction along inclusion of the affine pro-étale site into the pro-étale site induces an
equivalence of categories of sheaves of `Ab.{u + 1}`, or more generally any category
having large enough limits. -/
instance isEquivalence_sheafPushforwardContinuous_toProEt {A : Type*} [Category* A]
    [HasLimitsOfSize.{u, u + 1} A] :
    ((toProEt.{u} S).sheafPushforwardContinuous A
      (topology S) (ProEt.topology S)).IsEquivalence :=
  inferInstance

noncomputable abbrev minimalPrecoverage : Precoverage (AffineProEt S) :=
  AffinePro.minimalPrecoverage @Etale S

lemma minimalPrecoverage_le_finite : minimalPrecoverage S ≤ .finite _ :=
  AffinePro.minimalPrecoverage_le_finite @Etale S

variable {S} in
/-- A jointly surjective family of open immersions in the affine pro-étale site
generates a covering sieve for the Zariski topology. -/
lemma generate_mem_zariskiTopology {X : S.AffineProEt} {ι : Type*} {V : ι → S.AffineProEt}
    (g : ∀ i, V i ⟶ X) (hoi : ∀ i, IsOpenImmersion (g i).left)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((g i).left.base)) :
    Sieve.generate (Presieve.ofArrows V g) ∈ zariskiTopology S X := by
  rw [zariskiTopology_eq_toGrothendieck_zariskiPrecoverage]
  exact AffinePro.generate_mem_zariskiTopology g hoi hsurj

variable {S} in
/-- Pullback squares in the affine pro-étale site induce pullback squares of
underlying schemes. -/
lemma isPullback_left {P X Y Z : S.AffineProEt} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    IsPullback fst.left snd.left f.left g.left :=
  h.map (toProEt S ⋙ ProEt.forget S ⋙ Over.forget S)

variable {S} in
/-- Points of pullbacks in the pro-étale site surject onto compatible pairs of points. -/
lemma _root_.AlgebraicGeometry.Scheme.ProEt.exists_left_base_preimage
    {P X Y Z : S.ProEt} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X.left) (y : Y.left)
    (hxy : f.left.base x = g.left.base y) :
    ∃ p : P.left, fst.left.base p = x ∧ snd.left.base p = y :=
  exists_left_base_preimage_of_isPullback (h.map (ProEt.forget S ⋙ Over.forget S)) x y hxy

variable {S} in
/-- Points of pullbacks in the affine pro-étale site surject onto compatible pairs
of points. -/
lemma exists_left_base_preimage {P X Y Z : S.AffineProEt} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X.left) (y : Y.left)
    (hxy : f.left.base x = g.left.base y) :
    ∃ p : P.left, fst.left.base p = x ∧ snd.left.base p = y :=
  ProEt.exists_left_base_preimage (h.map (toProEt S)) x y hxy

private lemma indEtale_pi {R : Type u} [CommRing R] {I : Type u} [Finite I]
    (A : I → Type u) [∀ i, CommRing (A i)] (f : ∀ i, R →+* A i)
    (hf : ∀ i, MorphismProperty.ind.{u} (RingHom.toMorphismProperty @RingHom.Etale)
      (CommRingCat.ofHom (f i))) :
    MorphismProperty.ind.{u} (RingHom.toMorphismProperty @RingHom.Etale)
      (CommRingCat.ofHom (RingHom.pi f)) :=
  (RingHom.IndEtale.iff_ind_etale (RingHom.pi f)).mp <|
    RingHom.IndEtale.pi f fun i ↦ (RingHom.IndEtale.iff_ind_etale (f i)).mpr (hf i)

private lemma isCoverDense_changeProp (S : Scheme.{u}) :
    (MorphismProperty.Over.changeProp (P := proAffine @Etale) (P' := @WeaklyEtale)
      (Q := ⊤) (Q' := ⊤) S proAffineEtale_le_weaklyEtale le_rfl).IsCoverDense
      ((propQCPrecoverage @WeaklyEtale).comap
        (MorphismProperty.Over.forget @WeaklyEtale ⊤ S ⋙
          CategoryTheory.Over.forget S)).toGrothendieck :=
  isCoverDense_toProEt

variable {S} in
/-- Given a finite jointly surjective family `f i : V i ⟶ X` in the affine pro-étale site,
`W := Spec (∏ᵢ Γ(Vᵢ))` (the disjoint union of the `V i`) factors the family through a single
surjection `q : W ⟶ X` such that the pieces `j i : V i ⟶ W` form a disjoint Zariski cover of
`W`. -/
lemma exists_surjective_factorization {X : S.AffineProEt} {ι : Type u} [Finite ι]
    (V : ι → S.AffineProEt) (f : ∀ i, V i ⟶ X)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((f i).left.base)) :
    ∃ (W : S.AffineProEt) (q : W ⟶ X) (j : ∀ i, V i ⟶ W),
      Surjective q.left ∧ (∀ i, j i ≫ q = f i) ∧ (∀ i, IsOpenImmersion (j i).left) ∧
      (∀ w : W.left, ∃ i, w ∈ Set.range ((j i).left.base)) ∧
      (Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
        (Set.range ((j l).left.base))) :=
  AffinePro.exists_surjective_factorization @Etale S indEtale_pi V f hsurj

variable {S} in
/-- The sheaf condition for a finite, jointly surjective family in the affine pro-étale site
follows from the Zariski sheaf condition together with the sheaf condition for single
surjections. This is the key step in Bhatt–Scholze, Lemma 4.2.4. -/
lemma isSheafFor_ofArrows_of_finite {F : (AffineProEt S)ᵒᵖ ⥤ Type*}
    (h₁ : Presheaf.IsSheaf (zariskiTopology S) F)
    (h₂ : ∀ {U V : AffineProEt S} (f : U ⟶ V) [Surjective f.left],
      (Presieve.singleton f).IsSheafFor F)
    {X : S.AffineProEt} {ι : Type u} [Finite ι] (V : ι → S.AffineProEt) (f : ∀ i, V i ⟶ X)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((f i).left.base)) :
    (Presieve.ofArrows V f).IsSheafFor F := by
  rw [zariskiTopology_eq_toGrothendieck_zariskiPrecoverage] at h₁
  exact AffinePro.isSheafFor_ofArrows_of_finite @Etale S indEtale_pi h₁ h₂ V f hsurj

variable {S} in
/-- Any covering sieve of the affine pro-étale topology contains a finite jointly
surjective family. -/
lemma exists_finite_jointly_surjective_of_mem_topology {X : S.AffineProEt} {T : Sieve X}
    (hT : T ∈ topology S X) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → S.AffineProEt) (f : ∀ i, V i ⟶ X),
      (∀ i, T (f i)) ∧ ∀ x : X.left, ∃ i, x ∈ Set.range ((f i).left.base) := by
  have := isCoverDense_changeProp S
  exact AffinePro.exists_finite_jointly_surjective_of_mem_topology @Etale S
    proAffineEtale_le_weaklyEtale hT

/-- To show a presheaf of types is a sheaf on the affine pro-étale site, it suffices to show
it is a Zariski sheaf and satisfies the sheaf condition for single surjective morphisms. -/
lemma isSheaf {F : (AffineProEt S)ᵒᵖ ⥤ Type*}
    (h₁ : Presheaf.IsSheaf (zariskiTopology S) F)
    (h₂ : ∀ {U V : AffineProEt S} (f : U ⟶ V) [Surjective f.left],
      (Presieve.singleton f).IsSheafFor F) :
    Presheaf.IsSheaf (topology S) F := by
  have := isCoverDense_changeProp S
  rw [zariskiTopology_eq_toGrothendieck_zariskiPrecoverage] at h₁
  exact AffinePro.isSheaf @Etale S indEtale_pi proAffineEtale_le_weaklyEtale h₁ h₂

lemma generates_minimalPrecoverage :
    (minimalPrecoverage S).Generates (topology S) := by
  have := isCoverDense_changeProp S
  exact AffinePro.generates_minimalPrecoverage @Etale S indEtale_pi proAffineEtale_le_weaklyEtale

end AffineProEt

end AlgebraicGeometry.Scheme
