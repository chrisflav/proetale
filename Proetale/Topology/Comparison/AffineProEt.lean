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
import Proetale.Mathlib.AlgebraicGeometry.Sites.AffineRefinement
import Proetale.Mathlib.CategoryTheory.Limits.Preserves.Limits
import Proetale.Mathlib.CategoryTheory.MorphismProperty.Comma
import Proetale.Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Proetale.Mathlib.CategoryTheory.Sites.Finite
import Proetale.Mathlib.CategoryTheory.Sites.Grothendieck
import Proetale.Mathlib.CategoryTheory.Sites.MorphismProperty
import Proetale.Mathlib.CategoryTheory.Sites.Pullback
import Proetale.Morphisms.ProAffineEtale
import Proetale.Topology.Coherent.Affine
import Proetale.Topology.LocalProperties
import Proetale.Topology.Proetale.Sheafification

/-!
# Affine pro-étale site

In this file we study the small affine pro-étale site of a scheme `S`: Its objects
are affine schemes `X` that can be written as `X = limᵢ Xᵢ` where `Xᵢ` is an
affine étale `S`-scheme.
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

/-- A `proAffineEtale` morphism between affine schemes induces an ind-étale ring map
on global sections. -/
lemma indEtale_appTop_of_proAffineEtale {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    {f : X ⟶ Y} (hf : proAffineEtale f) : f.appTop.hom.IndEtale := by
  rw [← proAffineEtale_Spec_iff]
  have heq : Spec.map f.appTop = X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom := by
    rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
  rw [heq, proAffineEtale.cancel_left_of_respectsIso,
    proAffineEtale.cancel_right_of_respectsIso]
  exact hf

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
instance : HasPullbacks (AffineProEt S) := by
  -- `allowSynthFailures` is needed because the closure instance is registered on
  -- `proAffineEtale.overObj S`, but the goal here is phrased in terms of `commaObj`.
  apply (config := { allowSynthFailures := true })
    MorphismProperty.Comma.hasLimitsOfShape_of_closedUnderLimitsOfShape
  · exact inferInstanceAs (HasLimitsOfShape WalkingCospan (Over S))
  · exact inferInstanceAs ((proAffineEtale.overObj (X := S)).IsClosedUnderLimitsOfShape _)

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
          -- TODO: make this a separate lemma
          rw [Sieve.mem_ofObjects_iff]
          use i
          constructor
          exact 𝟙 _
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

noncomputable
def precoverage : Precoverage (AffineProEt S) :=
  Precoverage.comap (toProEt S ⋙ ProEt.forget S ⋙ Over.forget S) Scheme.proetalePrecoverage

/-- The forgetful functor from the affine pro-étale site to `Over S` creates pullbacks,
since `proAffineEtale` structure maps are closed under cospan limits in `Over S`. -/
noncomputable instance : CreatesLimitsOfShape WalkingCospan
    (MorphismProperty.Over.forget proAffineEtale ⊤ S) := by
  -- `allowSynthFailures` is needed because the closure instance is registered on
  -- `proAffineEtale.overObj S`, but the goal here is phrased in terms of `commaObj`.
  apply (config := { allowSynthFailures := true })
    MorphismProperty.Comma.forgetCreatesLimitsOfShapeOfClosed
  · exact inferInstanceAs (HasLimitsOfShape WalkingCospan (Over S))
  · exact inferInstanceAs ((proAffineEtale.overObj (X := S)).IsClosedUnderLimitsOfShape _)

instance : PreservesLimitsOfShape WalkingCospan (toProEt S) :=
  have : PreservesLimitsOfShape WalkingCospan (toProEt S ⋙ ProEt.forget S) :=
    inferInstanceAs <| PreservesLimitsOfShape WalkingCospan
      (MorphismProperty.Over.forget proAffineEtale ⊤ S)
  preservesLimitsOfShape_of_reflects_of_preserves (toProEt S) (ProEt.forget S)

variable (S) in
/-- The Zariski precoverage on the affine pro-étale site. -/
noncomputable def zariskiPrecoverage : Precoverage (AffineProEt S) :=
  Precoverage.comap (toProEt S ⋙ ProEt.forget S ⋙ Over.forget S) Scheme.zariskiPrecoverage
  deriving Precoverage.HasIsos, Precoverage.IsStableUnderComposition,
    Precoverage.IsStableUnderBaseChange

set_option backward.isDefEq.respectTransparency false in
/-- If a sieve on `(toProEt S).obj X` is a covering sieve for the Zariski topology on the
pro-étale site, it contains, for every point `x` of `X`, a basic open immersion of `X`
whose image contains `x` and which lies in the affine pro-étale site. -/
lemma exists_basicOpen_mem_of_mem_zariskiTopology {X : S.AffineProEt}
    {T : Sieve ((toProEt S).obj X)}
    (hT : T ∈ ProEt.zariskiTopology S ((toProEt S).obj X)) :
    ∃ (Z : X.left → S.AffineProEt) (ι : ∀ x, Z x ⟶ X),
      (∀ x, IsOpenImmersion (ι x).left) ∧ (∀ x, x ∈ Set.range (ι x).left.base) ∧
      (∀ x, T ((toProEt S).map (ι x))) := by
  have := Scheme.locallyCoverDense_of_le (P := @IsOpenImmersion) (Q := @WeaklyEtale) S
    (fun _ _ _ _ ↦ inferInstance)
  have hTP : T.functorPushforward (MorphismProperty.Over.forget @WeaklyEtale ⊤ S) ∈
      S.overGrothendieckTopology @IsOpenImmersion X.toComma :=
    (@Functor.mem_restrictedTopology_iff (weaklyEtale.Over ⊤ S) _ _ _
      (MorphismProperty.Over.forget @WeaklyEtale ⊤ S)
      (S.overGrothendieckTopology @IsOpenImmersion) _ _ _ ((toProEt S).obj X) T).mp hT
  obtain ⟨𝒰, _, hle⟩ :=
    (Scheme.mem_overGrothendieckTopology (S := S) (P := @IsOpenImmersion)
      X.toComma _).mp hTP
  have hcov : ⋃ j, Set.range (𝒰.f j).base = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, y, hy⟩ := Scheme.Cover.exists_eq 𝒰 x
    exact Set.mem_iUnion.mpr ⟨j, y, hy⟩
  obtain ⟨idx, g, e, hmem, he⟩ :=
    exists_basicOpen_lift_of_isAffine_cover 𝒰.f hcov
  let Z : X.left → S.AffineProEt := fun x ↦
    AffineProEt.mk ((X.left.basicOpen (g x)).ι ≫ X.hom)
      (proAffineEtale.comp_mem _ _ (proAffineEtale.of_isAffine _) X.prop)
  let ι' : ∀ x, Z x ⟶ X := fun x ↦
    MorphismProperty.Over.homMk (X.left.basicOpen (g x)).ι
  -- For each `x : X.left` the basic open `D(g x)` factors through some `Z'` in the
  -- pushforward sieve, hence `(ι' x)` itself lies in `T`.
  have hT_map : ∀ x : X.left, T ((toProEt S).map (ι' x)) := by
    intro x
    obtain ⟨Z', h, k, hTh, hcomp⟩ :=
      hle ((𝒰.X (idx x)).asOver S) ((𝒰.f (idx x)).asOver S) ⟨idx x⟩
    have hk_over : k.left ≫ h.left = 𝒰.f (idx x) := by
      simpa using (congr_arg Over.Hom.left hcomp).symm
    have hZ' : Z'.hom = h.left ≫ X.hom := by
      simpa using h.toCommaMorphism.w.symm
    have h_assoc : (e x ≫ k.left) ≫ h.left = (X.left.basicOpen (g x)).ι := by
      rw [Category.assoc, hk_over, he]
    have heq : (e x ≫ k.left) ≫ Z'.hom = (Z x).hom := by
      rw [hZ', ← Category.assoc, h_assoc]
      rfl
    let f_x : (toProEt S).obj (Z x) ⟶ Z' :=
      MorphismProperty.Over.homMk (e x ≫ k.left) heq
    have : f_x ≫ h = (toProEt S).map (ι' x) :=
      MorphismProperty.Over.Hom.ext h_assoc
    rw [← this]
    exact T.downward_closed hTh f_x
  exact ⟨Z, ι', fun x ↦ inferInstanceAs (IsOpenImmersion (X.left.basicOpen (g x)).ι),
    fun x ↦ ⟨⟨x, hmem x⟩, rfl⟩, hT_map⟩

instance : (toProEt S).LocallyCoverDense (ProEt.zariskiTopology S) := by
  refine ⟨fun {X} ⟨T, hT⟩ ↦ ?_⟩
  obtain ⟨Z, ι', hoi, hrange, hT_map⟩ :=
    exists_basicOpen_mem_of_mem_zariskiTopology hT
  -- Reduce to producing, pointwise, an element of the generating Zariski precoverage.
  change Sieve.functorPushforward (toProEt S) (Sieve.functorPullback (toProEt S) T) ∈
    S.smallGrothendieckTopology (P := @IsOpenImmersion) (Q := @WeaklyEtale) ((toProEt S).obj X)
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
      (P := @IsOpenImmersion) (Q := @WeaklyEtale) S (fun _ _ _ _ ↦ inferInstance)]
  apply (Scheme.mem_toGrothendieck_smallPretopology _ _).mpr
  intro x
  obtain ⟨y, hy⟩ := hrange x
  refine ⟨(toProEt S).obj (Z x), (toProEt S).map (ι' x), y, ?_, hoi x, hy⟩
  exact ⟨Z x, ι' x, 𝟙 _, hT_map x, (Category.id_comp _).symm⟩

variable (S)

noncomputable def topology : GrothendieckTopology S.AffineProEt :=
  (toProEt S).inducedTopology (ProEt.topology S)

noncomputable def zariskiTopology : GrothendieckTopology S.AffineProEt :=
  (toProEt S).restrictedTopology (ProEt.zariskiTopology S)

lemma zariskiTopology_le_topology : zariskiTopology S ≤ topology S := by
  intro X R hR
  rw [topology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  rw [zariskiTopology, Functor.mem_restrictedTopology_iff] at hR
  exact ProEt.zariskiTopology_le_topology _ _ hR

lemma zariskiTopology_eq_toGrothendieck_zariskiPrecoverage :
    zariskiTopology S = (zariskiPrecoverage S).toGrothendieck := by
  refine le_antisymm (fun X T hT ↦ ?_) ?_
  · -- A Zariski covering sieve contains a pointwise family of basic open immersions,
    -- which is a covering in the Zariski precoverage.
    rw [zariskiTopology, Functor.mem_restrictedTopology_iff] at hT
    obtain ⟨Z, ι, hoi, hrange, hTmem⟩ := exists_basicOpen_mem_of_mem_zariskiTopology hT
    have hT' : ∀ x, T (ι x) := fun x ↦ by
      have h := hTmem x
      rwa [Sieve.functorPushforward_apply,
        Sieve.mem_functorPushforward_iff_of_full_of_faithful] at h
    refine GrothendieckTopology.superset_covering _
      (S := Sieve.generate (Presieve.ofArrows Z ι)) ?_ ?_
    · rw [Sieve.generate_le_iff]
      rintro - - ⟨x⟩
      exact hT' x
    · refine Precoverage.generate_mem_toGrothendieck ?_
      simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
        Functor.comp_obj, Over.forget_obj, Functor.comp_map,
        ProEt.forget_map, Over.forget_map, toProEt_map,
        Scheme.ofArrows_mem_precoverage_iff]
      exact ⟨fun x ↦ ⟨x, hrange x⟩, hoi⟩
  · rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro X R hR
    obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
    rw [GrothendieckTopology.mem_toPrecoverage_iff]
    simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      Functor.comp_obj, Over.forget_obj, Functor.comp_map,
      ProEt.forget_map, Over.forget_map, toProEt_map,
      Scheme.ofArrows_mem_precoverage_iff] at hR
    obtain ⟨hsurj, hoi⟩ := hR
    rw [zariskiTopology, Functor.mem_restrictedTopology_iff]
    dsimp only [ProEt.zariskiTopology]
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
        (P := @IsOpenImmersion) (Q := @WeaklyEtale) S (fun _ _ _ _ ↦ inferInstance)]
    apply (Scheme.mem_toGrothendieck_smallPretopology _ _).mpr
    intro x
    obtain ⟨i, y, hy⟩ := hsurj x
    refine ⟨(toProEt S).obj (Y i), (toProEt S).map (f i), y, ?_, hoi i, hy⟩
    exact ⟨Y i, f i, 𝟙 _, ⟨Y i, 𝟙 _, f i, ⟨i⟩, Category.id_comp _⟩,
      (Category.id_comp _).symm⟩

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

/-- The restriction of sheafs on the pro-étale site to sheaf on the affine pro-étale site. -/
noncomputable
def sheafPushforward :
    Sheaf (ProEt.topology S) A ⥤ Sheaf (AffineProEt.topology S) A :=
  (toProEt S).sheafPushforwardContinuous _ _ _

lemma _root_.AlgebraicGeometry.Scheme.OpenCover.exists_finite_restrictIndex_mem {X : Scheme.{u}}
    [CompactSpace X] (𝒰 : X.OpenCover) :
    ∃ (ι : Type u) (_ : Finite ι) (s : ι → 𝒰.I₀),
      (𝒰.restrictIndex s).presieve₀ ∈ Scheme.zariskiPrecoverage X :=
  ⟨𝒰.finiteSubcover.I₀, inferInstance, _, 𝒰.finiteSubcover.mem₀⟩

noncomputable
def minimalPrecoverage : Precoverage (AffineProEt S) :=
  -- Finite Zariski coverings
  (.finite _ ⊓ zariskiPrecoverage S) ⊔
  -- Singleton coverings by surjective morphisms
  (.singleton _ ⊓ MorphismProperty.precoverage (fun _ _ f ↦ Surjective f.left))

lemma minimalPrecoverage_le_finite : minimalPrecoverage S ≤ .finite _ := by
  rw [minimalPrecoverage, sup_le_iff]
  exact ⟨inf_le_left, le_trans inf_le_left (Precoverage.singleton_le_finite _)⟩

lemma _root_.CategoryTheory.Presieve.IsSheafFor.of_le {C : Type*} [Category* C]
    {F : Cᵒᵖ ⥤ Type*}
    {X : C} {R S : Presieve X} (hle : R ≤ S)
    (h₁ : Presieve.IsSheafFor F R)
    (h₂ : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f →
      Presieve.IsSeparatedFor F (Sieve.pullback f (.generate R)).arrows) :
    Presieve.IsSheafFor F S := by
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨fun x t₁ t₂ ht₁ ht₂ ↦ ?_, ?_⟩
  · exact h₁.isSeparatedFor _ _ _ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
      (Presieve.isAmalgamation_restrict hle x t₂ ht₂)
  · intro x hx
    use h₁.amalgamate _ (hx.restrict hle)
    intro W j hj
    apply (h₂ hj).ext
    intro Y f ⟨U, v, v', hv', heq⟩
    rw [← comp_apply, ← F.map_comp, ← op_comp, ← heq, op_comp, F.map_comp, comp_apply,
      h₁.valid_glue _ _ hv', Presieve.FamilyOfElements.restrict,
      hx _ _ (hle _ _ hv') hj heq]

lemma _root_.CategoryTheory.Presieve.IsSeparatedFor.of_le {C : Type*} [Category* C]
    {F : Cᵒᵖ ⥤ Type*} {X : C} {R R' : Presieve X} (h : Presieve.IsSeparatedFor F R)
    (hle : R ≤ R') :
    Presieve.IsSeparatedFor F R' := fun x t₁ t₂ ht₁ ht₂ ↦
  h (x.restrict hle) t₁ t₂ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

/-- A finite product of ind-étale ring homomorphisms is ind-étale. -/
lemma _root_.RingHom.IndEtale.pi {R : Type u} [CommRing R] {I : Type u} [Finite I]
    {A : I → Type u} [∀ i, CommRing (A i)] (f : ∀ i, R →+* A i)
    (hf : ∀ i, (f i).IndEtale) :
    (RingHom.pi f).IndEtale := by
  let : ∀ i, Algebra R (A i) := fun i ↦ (f i).toAlgebra
  have : ∀ i, Algebra.IndEtale R (A i) := hf
  have h : (RingHom.pi f).toAlgebra = Pi.algebra I A := by
    apply Algebra.algebra_ext
    intro r
    rfl
  change @Algebra.IndEtale R (∀ i, A i) _ _ (RingHom.pi f).toAlgebra
  rw [h]
  infer_instance

variable {S} in
/-- A jointly surjective family of open immersions in the affine pro-étale site
generates a covering sieve for the Zariski topology. -/
lemma generate_mem_zariskiTopology {X : S.AffineProEt} {ι : Type*} {V : ι → S.AffineProEt}
    (g : ∀ i, V i ⟶ X) (hoi : ∀ i, IsOpenImmersion (g i).left)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((g i).left.base)) :
    Sieve.generate (Presieve.ofArrows V g) ∈ zariskiTopology S X := by
  rw [zariskiTopology_eq_toGrothendieck_zariskiPrecoverage]
  refine Precoverage.generate_mem_toGrothendieck ?_
  simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    Functor.comp_obj, Over.forget_obj, Functor.comp_map,
    ProEt.forget_map, Over.forget_map, toProEt_map,
    Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨hsurj, hoi⟩

variable {S} in
/-- Pullback squares in the affine pro-étale site induce pullback squares of
underlying schemes. -/
lemma isPullback_left {P X Y Z : S.AffineProEt} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    IsPullback fst.left snd.left f.left g.left :=
  h.map (toProEt S ⋙ ProEt.forget S ⋙ Over.forget S)

variable {S} in
/-- Points of pullbacks in the affine pro-étale site surject onto compatible pairs
of points. -/
lemma exists_left_base_preimage {P X Y Z : S.AffineProEt} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X.left) (y : Y.left)
    (hxy : f.left.base x = g.left.base y) :
    ∃ p : P.left, fst.left.base p = x ∧ snd.left.base p = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  have hL := isPullback_left h
  refine ⟨hL.isoPullback.inv.base z, ?_, ?_⟩
  · calc fst.left.base (hL.isoPullback.inv.base z)
        = (hL.isoPullback.inv ≫ fst.left).base z := rfl
      _ = (pullback.fst f.left g.left).base z := by rw [hL.isoPullback_inv_fst]
      _ = x := hz₁
  · calc snd.left.base (hL.isoPullback.inv.base z)
        = (hL.isoPullback.inv ≫ snd.left).base z := rfl
      _ = (pullback.snd f.left g.left).base z := by rw [hL.isoPullback_inv_snd]
      _ = y := hz₂

set_option maxHeartbeats 1600000 in
-- Disjoint union factorization over Spec (∏ Γ(Vᵢ)) elaborates many Spec/sigmaSpec steps.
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
        (Set.range ((j l).left.base))) := by
  -- The product of the rings of global sections; `Spec` of it is the disjoint union.
  let R : CommRingCat.{u} := .of (Π i, Γ((V i).left, ⊤))
  let φ : Γ(X.left, ⊤) ⟶ R := CommRingCat.ofHom (RingHom.pi fun i ↦ ((f i).left.appTop).hom)
  have hφ : φ.hom.IndEtale :=
    RingHom.IndEtale.pi _ fun i ↦ indEtale_appTop_of_proAffineEtale (proAffineEtale_hom (f i))
  let q₀ : Spec R ⟶ X.left := Spec.map φ ≫ X.left.isoSpec.inv
  have hq₀ : proAffineEtale q₀ :=
    (MorphismProperty.cancel_right_of_respectsIso _ _ _).mpr (proAffineEtale_Spec_iff.mpr hφ)
  let W : S.AffineProEt := mk (q₀ ≫ X.hom) (proAffineEtale.comp_mem _ _ hq₀ X.prop)
  let q : W ⟶ X := MorphismProperty.Over.homMk q₀ rfl trivial
  let e : ∀ i, (V i).left ⟶ Spec R := fun i ↦
    (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ i))
  have he : ∀ i, e i ≫ q₀ = (f i).left := by
    intro i
    have h1 : φ ≫ CommRingCat.ofHom (Pi.evalRingHom _ i) = (f i).left.appTop := by
      ext x
      change (RingHom.pi fun k ↦ ((f k).left.appTop).hom) x i = _
      rw [RingHom.pi_apply]
    change ((V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ i))) ≫
      Spec.map φ ≫ X.left.isoSpec.inv = (f i).left
    rw [Category.assoc, ← Spec.map_comp_assoc, h1, Scheme.isoSpec_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hw : ∀ i, e i ≫ W.hom = (V i).hom := fun i ↦ by
    change e i ≫ q₀ ≫ X.hom = (V i).hom
    rw [← Category.assoc, he i, MorphismProperty.Over.w (f i)]
  let j : ∀ i, V i ⟶ W := fun i ↦ MorphismProperty.Over.homMk (e i) (hw i) trivial
  have hcomp : ∀ i, j i ≫ q = f i := by
    intro i
    apply MorphismProperty.Over.Hom.ext
    rw [MorphismProperty.Comma.comp_left]
    exact he i
  have hoiSpec (i : ι) : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i))) := by
    rw [← ι_sigmaSpec (fun k ↦ Γ((V k).left, ⊤)) i]
    infer_instance
  have hoi : ∀ i, IsOpenImmersion (j i).left := fun i ↦ by
    have hj : (j i).left = (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) := rfl
    rw [hj]
    have := hoiSpec i
    infer_instance
  have hcov : ∀ w : W.left, ∃ i, w ∈ Set.range ((j i).left.base) := by
    intro w
    obtain ⟨p, hp⟩ := (sigmaSpec fun i ↦ Γ((V i).left, ⊤)).surjective w
    obtain ⟨i, y, hy⟩ : ∃ (i : ι) (y : Spec (Γ((V i).left, ⊤))),
        ((sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i) y = p :=
      ⟨_, (sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).covers p⟩
    have h2 : (V i).left.isoSpec.inv ≫ e i =
        Spec.map (CommRingCat.ofHom
          (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) := by
      change (V i).left.isoSpec.inv ≫ (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) = _
      rw [Iso.inv_hom_id_assoc]
    have hmor : (V i).left.isoSpec.inv ≫ (j i).left =
        (sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i ≫
          sigmaSpec fun k ↦ Γ((V k).left, ⊤) := by
      have hj : (j i).left = e i := rfl
      rw [hj, h2, show (sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i =
        Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i from rfl, ι_sigmaSpec]
    refine ⟨i, (V i).left.isoSpec.inv y, ?_⟩
    calc (j i).left ((V i).left.isoSpec.inv y)
        = ((V i).left.isoSpec.inv ≫ (j i).left) y := (Scheme.Hom.comp_apply _ _ _).symm
      _ = ((sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i ≫
            sigmaSpec fun k ↦ Γ((V k).left, ⊤)) y := congrArg (fun g ↦ g y) hmor
      _ = (sigmaSpec fun k ↦ Γ((V k).left, ⊤))
            ((sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i y) :=
          Scheme.Hom.comp_apply _ _ _
      _ = (sigmaSpec fun k ↦ Γ((V k).left, ⊤)) p := by rw [hy]
      _ = w := hp
  have hq₀surj : Function.Surjective q₀.base := by
    intro x
    obtain ⟨i, y, hy⟩ := hsurj x
    refine ⟨(e i).base y, ?_⟩
    calc q₀.base ((e i).base y) = (e i ≫ q₀).base y := rfl
      _ = (f i).left.base y := by rw [he i]
      _ = x := hy
  have key : ∀ (i : ι) (c : (V i).left),
      (j i).left c =
        (sigmaSpec fun k ↦ Γ((V k).left, ⊤))
          ((Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i) ((V i).left.isoSpec.hom c)) := by
    intro i c
    have hj : (j i).left = (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) := rfl
    calc (j i).left c
        = (Spec.map (CommRingCat.ofHom
            (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)))
            ((V i).left.isoSpec.hom c) := by
          rw [hj]; exact Scheme.Hom.comp_apply _ _ _
      _ = (Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i ≫ sigmaSpec fun k ↦ Γ((V k).left, ⊤))
            ((V i).left.isoSpec.hom c) :=
          congrArg (fun g ↦ g ((V i).left.isoSpec.hom c))
            (ι_sigmaSpec (fun k ↦ Γ((V k).left, ⊤)) i).symm
      _ = (sigmaSpec fun k ↦ Γ((V k).left, ⊤))
            ((Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i) ((V i).left.isoSpec.hom c)) :=
          Scheme.Hom.comp_apply _ _ _
  have hdisj : Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
      (Set.range ((j l).left.base)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    have hinj : Function.Injective (sigmaSpec fun m ↦ Γ((V m).left, ⊤)).base :=
      (sigmaSpec fun m ↦ Γ((V m).left, ⊤)).isOpenEmbedding.injective
    have heq : (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) k) ((V k).left.isoSpec.hom a) =
        (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) l) ((V l).left.isoSpec.hom b) := by
      apply hinj
      rw [← key k a, ← key l b]
      exact ha.trans hb.symm
    have hd := disjoint_opensRange_sigmaι (fun m ↦ Spec (Γ((V m).left, ⊤))) k l hkl
    have hmem : (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) k) ((V k).left.isoSpec.hom a) ∈
        (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) k).opensRange ⊓
          (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) l).opensRange :=
      ⟨⟨_, rfl⟩, ⟨_, heq.symm⟩⟩
    simpa using hd.le_bot hmem
  exact ⟨W, q, j, ⟨hq₀surj⟩, hcomp, hoi, hcov, hdisj⟩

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
  replace h₁ := (isSheaf_iff_isSheaf_of_type _ _).mp h₁
  obtain ⟨W, q, j, hq, hcomp, hoi, hcov, -⟩ := exists_surjective_factorization V f hsurj
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  -- Step 1: glue the `x i` over the Zariski cover `{j i}` of `W` to obtain `z : F(W)`.
  have hW : (Presieve.ofArrows V j).IsSheafFor F :=
    (Presieve.isSheafFor_iff_generate _).mpr (h₁ _ (generate_mem_zariskiTopology j hoi hcov))
  rw [Presieve.isSheafFor_arrows_iff] at hW
  obtain ⟨z, hz, hzuniq⟩ := hW x (fun a b Q ga gb hab ↦ hx a b Q ga gb (by
    rw [← hcomp a, ← hcomp b, ← Category.assoc, hab, Category.assoc]))
  -- Step 2: the singleton family `q ↦ z` is compatible. This is checked on a Zariski cover
  -- by double pullbacks, using compatibility of `x` over `X`.
  have hsep : ∀ {Q : S.AffineProEt} (g₁ g₂ : Q ⟶ W), g₁ ≫ q = g₂ ≫ q →
      F.map g₁.op z = F.map g₂.op z := by
    intro Q g₁ g₂ hg
    have hAoi : ∀ a : ι, IsOpenImmersion (pullback.fst g₁ (j a)).left := fun a ↦
      MorphismProperty.of_isPullback
        (isPullback_left (IsPullback.of_hasPullback g₁ (j a)).flip) (hoi a)
    have hBoi : ∀ a b : ι,
        IsOpenImmersion (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b)).left := fun a b ↦
      MorphismProperty.of_isPullback
        (isPullback_left (IsPullback.of_hasPullback (pullback.fst g₁ (j a) ≫ g₂) (j b)).flip)
        (hoi b)
    let r : ∀ p : ι × ι, pullback (pullback.fst g₁ (j p.1) ≫ g₂) (j p.2) ⟶ Q := fun p ↦
      pullback.fst (pullback.fst g₁ (j p.1) ≫ g₂) (j p.2) ≫ pullback.fst g₁ (j p.1)
    have hroi : ∀ p : ι × ι, IsOpenImmersion (r p).left := fun p ↦ by
      have := hAoi p.1
      have := hBoi p.1 p.2
      change IsOpenImmersion
        (pullback.fst (pullback.fst g₁ (j p.1) ≫ g₂) (j p.2) ≫ pullback.fst g₁ (j p.1)).left
      rw [MorphismProperty.Comma.comp_left]
      infer_instance
    have hrcov : ∀ zq : Q.left, ∃ p : ι × ι, zq ∈ Set.range ((r p).left.base) := by
      intro zq
      obtain ⟨a, v₁, hv₁⟩ := hcov (g₁.left.base zq)
      obtain ⟨pA, hpA₁, hpA₂⟩ := exists_left_base_preimage
        (IsPullback.of_hasPullback g₁ (j a)) zq v₁ hv₁.symm
      obtain ⟨b, v₂, hv₂⟩ := hcov (g₂.left.base ((pullback.fst g₁ (j a)).left.base pA))
      obtain ⟨pB, hpB₁, hpB₂⟩ := exists_left_base_preimage
        (IsPullback.of_hasPullback (pullback.fst g₁ (j a) ≫ g₂) (j b)) pA v₂ (by
          calc (pullback.fst g₁ (j a) ≫ g₂).left.base pA
              = g₂.left.base ((pullback.fst g₁ (j a)).left.base pA) := rfl
            _ = (j b).left.base v₂ := hv₂.symm)
      refine ⟨⟨a, b⟩, pB, ?_⟩
      calc (r (a, b)).left.base pB
          = (pullback.fst g₁ (j a)).left.base
              ((pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b)).left.base pB) := rfl
        _ = (pullback.fst g₁ (j a)).left.base pA := by rw [hpB₁]
        _ = zq := hpA₁
    have hsepZ : (Presieve.ofArrows _ r).IsSeparatedFor F :=
      ((Presieve.isSheafFor_iff_generate _).mpr
        (h₁ _ (generate_mem_zariskiTopology r hroi hrcov))).isSeparatedFor
    refine hsepZ.ext fun Q' g' hg' ↦ ?_
    obtain ⟨p⟩ := hg'
    obtain ⟨a, b⟩ := p
    have e₁ : r (a, b) ≫ g₁ =
        (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.snd g₁ (j a)) ≫ j a := by
      change (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.fst g₁ (j a)) ≫ g₁ = _
      rw [Category.assoc, pullback.condition (f := g₁) (g := j a), Category.assoc]
    have e₂ : r (a, b) ≫ g₂ =
        pullback.snd (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ j b := by
      change (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.fst g₁ (j a)) ≫ g₂ = _
      rw [Category.assoc, pullback.condition (f := pullback.fst g₁ (j a) ≫ g₂) (g := j b)]
    have key : (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.snd g₁ (j a)) ≫ f a =
        pullback.snd (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ f b := by
      rw [← hcomp a, ← hcomp b, ← Category.assoc, ← Category.assoc, ← e₁, ← e₂,
        Category.assoc, Category.assoc, hg]
      simp only [r, Category.assoc]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      e₁, e₂]
    simp only [op_comp, Functor.map_comp_apply, hz]
    simpa using hx a b _ _ _ key
  -- Step 3: amalgamate `z` along the single surjection `q` using `h₂`.
  have : Surjective q.left := hq
  have hqsheaf := h₂ q
  rw [← Presieve.ofArrows_pUnit.{0}, Presieve.isSheafFor_arrows_iff] at hqsheaf
  obtain ⟨t, ht, htuniq⟩ := hqsheaf (fun _ ↦ z) fun _ _ Q g₁ g₂ hgq ↦ hsep g₁ g₂ hgq
  refine ⟨t, fun i ↦ ?_, fun t' ht' ↦ ?_⟩
  · rw [← hcomp i, op_comp, Functor.map_comp_apply, ht PUnit.unit, hz i]
  · refine htuniq t' fun _ ↦ ?_
    refine hzuniq (F.map q.op t') fun i ↦ ?_
    rw [← Functor.map_comp_apply, ← op_comp, hcomp i]
    exact ht' i

variable {S} in
/-- Any covering sieve of the affine pro-étale topology contains a finite jointly
surjective family. -/
lemma exists_finite_jointly_surjective_of_mem_topology {X : S.AffineProEt} {T : Sieve X}
    (hT : T ∈ topology S X) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → S.AffineProEt) (f : ∀ i, V i ⟶ X),
      (∀ i, T (f i)) ∧ ∀ x : X.left, ∃ i, x ∈ Set.range ((f i).left.base) := by
  have hT' : T.functorPushforward (toProEt S) ∈ ProEt.topology S ((toProEt S).obj X) :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense (toProEt S) (ProEt.topology S) T).mp hT
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hT'
  obtain ⟨R, hR, hle⟩ := hT'
  rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
  obtain ⟨E, rfl⟩ := hR
  -- The underlying scheme-level cover is quasi-compact, and `X.left` is affine, so finitely
  -- many components hit every point.
  have hmem : (E.toPreZeroHypercover.map (ProEt.forget S ⋙ Over.forget S)).presieve₀ ∈
      Scheme.proetalePrecoverage X.left := by
    rw [PreZeroHypercover.presieve₀_map]
    exact E.mem₀
  have hqc : QuasiCompactCover (E.toPreZeroHypercover.map (ProEt.forget S ⋙ Over.forget S)) := by
    rw [← Scheme.presieve₀_mem_qcPrecoverage_iff]
    exact hmem.1
  have hcompact : IsCompact ((⊤ : X.left.Opens) : Set X.left) := by
    rw [TopologicalSpace.Opens.coe_top]
    exact isCompact_univ
  obtain ⟨n, a, Vo, hVo, hcov⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact
    (E.toPreZeroHypercover.map (ProEt.forget S ⋙ Over.forget S)) (U := ⊤) hcompact
  -- Each of the chosen components factors through an arrow of `T`.
  have hpush : ∀ k : Fin n, ∃ (Z : S.AffineProEt) (t : Z ⟶ X)
      (l : E.X (a k) ⟶ (toProEt S).obj Z),
      T t ∧ E.f (a k) = l ≫ (toProEt S).map t := fun k ↦ hle _ _ (Presieve.ofArrows.mk (a k))
  choose Z t l ht hfac using hpush
  refine ⟨ULift.{u} (Fin n), inferInstance, fun k ↦ Z k.down, fun k ↦ t k.down,
    fun k ↦ ht k.down, ?_⟩
  intro x
  have hx : x ∈ ((⊤ : X.left.Opens) : Set X.left) := by
    rw [TopologicalSpace.Opens.coe_top]
    trivial
  rw [← hcov] at hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨w, -, hw⟩ := hk
  refine ⟨⟨k⟩, (l k).left.base w, ?_⟩
  have h1 : (E.f (a k)).left = (l k).left ≫ ((toProEt S).map (t k)).left := by
    rw [hfac k]
    rfl
  have h2 : (E.f (a k)).left.base w = x := hw
  rw [h1] at h2
  exact h2

/-- To show a presheaf of types is a sheaf on the affine pro-étale site, it suffices to show
it is a Zariksi sheaf and satifies the sheaf condition for single surjective morphisms. -/
lemma isSheaf {F : (AffineProEt S)ᵒᵖ ⥤ Type*}
    (h₁ : Presheaf.IsSheaf (zariskiTopology S) F)
    (h₂ : ∀ {U V : AffineProEt S} (f : U ⟶ V) [Surjective f.left],
      (Presieve.singleton f).IsSheafFor F) :
    Presheaf.IsSheaf (topology S) F := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X T hT
  obtain ⟨ι, _, V, f, hmem, hsurj⟩ := exists_finite_jointly_surjective_of_mem_topology hT
  refine Presieve.IsSheafFor.of_le (R := Presieve.ofArrows V f) ?_
    (isSheafFor_ofArrows_of_finite h₁ h₂ V f hsurj) ?_
  · rintro Y g ⟨i⟩
    exact hmem i
  · intro Y g hg
    have hsurj' : ∀ y : Y.left, ∃ i, y ∈ Set.range ((pullback.snd (f i) g).left.base) := by
      intro y
      obtain ⟨i, v, hv⟩ := hsurj (g.left.base y)
      obtain ⟨p, -, hp⟩ := exists_left_base_preimage (IsPullback.of_hasPullback (f i) g) v y hv
      exact ⟨i, p, hp⟩
    refine ((isSheafFor_ofArrows_of_finite h₁ h₂ _ _ hsurj').isSeparatedFor).of_le ?_
    rintro Q' h' ⟨i⟩
    exact ⟨V i, pullback.fst (f i) g, f i, ⟨i⟩, pullback.condition⟩

lemma generates_minimalPrecoverage :
      (minimalPrecoverage S).Generates (topology S) where
  le_toPrecoverage := by
    -- TODO: clean up these proofs when the induced topology is refactored
    rw [minimalPrecoverage, sup_le_iff]
    refine ⟨?_, ?_⟩
    · refine le_trans inf_le_right ?_
      intro X R hR
      simp only [topology, GrothendieckTopology.mem_toPrecoverage_iff,
        Functor.mem_inducedTopology_iff_of_isCoverDense]
      rw [ProEt.topology, ← Sieve.generate_map_eq_functorPushforward]
      refine Precoverage.generate_mem_toGrothendieck ?_
      simp only [ProEt.precoverage, Precoverage.mem_comap_iff, Functor.comp_obj,
        Over.forget_obj, Presieve.map_comp]
      simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Functor.comp_obj,
        Over.forget_obj, Presieve.map_comp] at hR
      exact zariskiPrecoverage_le_propQCPrecoverage _ hR
    · rintro X R ⟨⟨Y, f, rfl⟩, hf⟩
      simp only [MorphismProperty.singleton_mem_precoverage_iff] at hf
      simp only [topology, ProEt.topology, GrothendieckTopology.mem_toPrecoverage_iff,
        Functor.mem_inducedTopology_iff_of_isCoverDense]
      rw [← Sieve.generate_map_eq_functorPushforward]
      refine Precoverage.generate_mem_toGrothendieck ?_
      simp only [ProEt.precoverage, Presieve.map_singleton, toProEt_map, Precoverage.mem_comap_iff,
        Functor.comp_obj, Over.forget_obj, Functor.comp_map,
        ProEt.forget_map, Comma.Hom.hom_mk, Over.forget_map]
      exact f.left.singleton_mem_propQCPrecoverage inferInstance
  isSheaf_of_forall_max F hF := by
    rw [← isSheaf_iff_isSheaf_of_type]
    refine isSheaf _ ?_ ?_
    · rw [isSheaf_iff_isSheaf_of_type]
      intro X R hR
      rw [zariskiTopology_eq_toGrothendieck_zariskiPrecoverage] at hR
      rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
      simp_rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
      obtain ⟨_, ⟨𝒰, _, rfl⟩, hle⟩ := hR
      obtain ⟨ι, hι, s, hs⟩ := Scheme.OpenCover.exists_finite_restrictIndex_mem (X := X.left)
        (𝒰.map _ le_rfl)
      let 𝒱 : (zariskiPrecoverage S).ZeroHypercover X :=
        ⟨𝒰.restrictIndex s, by
          simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Functor.comp_obj,
            Over.forget_obj, Presieve.map_ofArrows,
            PreZeroHypercover.restrictIndex_f, Functor.comp_map, toProEt_map,
            ProEt.forget_map, Comma.Hom.hom_mk, Over.forget_map]
          exact hs⟩
      have : Finite 𝒱.I₀ := hι
      refine Presieve.IsSheafFor.of_le (R := 𝒱.presieve₀) (le_trans (by simp [𝒱]) hle) ?_ ?_
      · apply hF
        refine .inl ⟨?_, 𝒱.mem₀⟩
        simp [Set.finite_range]
      · intro Y f hf
        rw [← Sieve.pullbackArrows_comm, ← Presieve.isSeparatedFor_iff_generate]
        rw [← 𝒱.presieve₀_pullback₁]
        apply (hF _ _).isSeparatedFor
        refine .inl ⟨?_, (𝒱.pullback₂ _).mem₀⟩
        have : Finite (PreZeroHypercover.pullback₂ f 𝒱.toPreZeroHypercover).I₀ := hι
        simpa [Precoverage.mem_finite_iff] using Set.finite_range
          (fun i ↦ (⟨(PreZeroHypercover.pullback₂ f 𝒱.toPreZeroHypercover).X i,
            pullback.snd (𝒱.f i) f⟩ : Σ Y, Y ⟶ _))
    · intro U V f hf
      apply hF
      exact .inr ⟨by simp, by simpa⟩

end AffineProEt

end AlgebraicGeometry.Scheme
