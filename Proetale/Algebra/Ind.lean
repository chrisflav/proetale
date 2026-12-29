/-
Copyright (c) 2025 Jiedong Jiang, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang, Christian Merten
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Ind
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHomProperties
import Proetale.Mathlib.Algebra.Category.CommAlgCat.Limits
import Proetale.Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
import Proetale.Mathlib.CategoryTheory.MorphismProperty.IndSpreads

/-!
# General `Ind-P` theory for properties of ring homomorphisms

This file provides generic, cancellation-free (`Regime 2`-compatible) infrastructure for
`MorphismProperty.ind P` and `ObjectProperty.ind (RingHom.toObjectProperty P R)` for any
property `P` of ring homomorphisms (e.g. `IsLocalIso`, `Etale`, `Smooth`, `Syntomic`,
`Flat ⊓ FinitePresentation`):

- Bridge between `RingHom.toMorphismProperty P` and `RingHom.toObjectProperty P R` under `ind`.
- `CommAlgCat.finitePresentation_le_isFinitelyPresentable` and
  `CommRingCat.le_isFinitelyPresentable_of_finitePresentation`: any `P ≤ FinitePresentation`
  consists of finitely presentable morphisms/objects, hence satisfies `ind (ind P) = ind P`.
- `MorphismProperty.isStableUnderComposition_ind_of_finitePresentation`: composition stability
  of `ind P` from `PreIndSpreads P` without requiring cancellation (`HasOfPrecompProperty`).
- `RingHom.IsStableUnderBaseChange.ind`: base-change stability of `ind P`.
- `CommAlgCat.isClosedUnderLimitsOfShape_discrete_of_pi` and `CommAlgCat.ind_pi`: finite
  products of `Ind-P` algebras whenever `P` is closed under finite products.
-/

variable {R : Type*} [CommRing R]

universe u v w w'

open CategoryTheory Limits Algebra

section

variable {R : Type u} {S : Type u} [CommRing R] [CommRing S] [Algebra R S]

variable (R) in
/-- The induced object property in the category of commutative `R`-algebras by
a property of ring homomorphisms. -/
def RingHom.toObjectProperty
    (P : ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S], (R →+* S) → Prop)
    (R : Type u) [CommRing R] :
    ObjectProperty (CommAlgCat.{v} R) :=
  fun S ↦ P (algebraMap R S)

@[simp]
lemma RingHom.toObjectProperty_iff
    (P : ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S], (R →+* S) → Prop)
    (S : CommAlgCat.{v} R) :
    RingHom.toObjectProperty P R S ↔ P (algebraMap R S) :=
  .rfl

lemma RingHom.RespectsIso.isClosedUnderIsomorphisms_toObjectProperty
    {P : ∀ {R : Type u} {S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) (R : Type u) [CommRing R] :
    (RingHom.toObjectProperty P R).IsClosedUnderIsomorphisms := by
  refine ⟨fun {A B} e hA ↦ ?_⟩
  rw [toObjectProperty_iff, ← (CommAlgCat.algEquivOfIso e).toAlgHom.comp_algebraMap]
  exact hP.1 (algebraMap R A) (CommAlgCat.algEquivOfIso e).toRingEquiv hA

lemma RingHom.RespectsIso.ind_toMorphismProperty_iff_ind_toObjectProperty
    (P : ∀ {R : Type u} {S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
    (hP : RingHom.RespectsIso P) :
    MorphismProperty.ind.{w} (RingHom.toMorphismProperty P) (CommRingCat.ofHom <| algebraMap R S) ↔
      ObjectProperty.ind.{w} (RingHom.toObjectProperty P R) (CommAlgCat.of R S) := by
  have := hP.isClosedUnderIsomorphisms_toObjectProperty R
  rw [MorphismProperty.ind_iff_ind_underMk,
    ← ObjectProperty.ind_iff_of_equivalence (RingHom.toObjectProperty P R)
      (commAlgCatEquivUnder (.of R)).symm]
  rfl

end

section GenericInd

/-- The object property on commutative `R`-algebras of being finitely presented. -/
def CommAlgCat.finitePresentation (R : Type u) [CommRing R] : ObjectProperty (CommAlgCat.{u} R) :=
  fun S ↦ RingHom.FinitePresentation (algebraMap R S)

/-- Finitely presented `R`-algebras are finitely presentable objects in `CommAlgCat R`. -/
lemma CommAlgCat.finitePresentation_le_isFinitelyPresentable (R : Type u) [CommRing R] :
    CommAlgCat.finitePresentation R ≤
      ObjectProperty.isFinitelyPresentable.{u} (CommAlgCat.{u} R) := by
  intro S hS
  have hunder : IsFinitelyPresentable.{u} ((commAlgCatEquivUnder (.of R)).functor.obj S) :=
    CommRingCat.isFinitelyPresentable_under _ _ hS
  have : Fact (Cardinal.aleph0 : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  exact (isCardinalPresentable_iff_of_isEquivalence (X := S) (κ := .aleph0)
    (commAlgCatEquivUnder (.of R)).functor).mp hunder

/-- Any morphism property of commutative rings implying finite presentation consists of
finitely presentable morphisms in `CommRingCat`. -/
lemma CommRingCat.le_isFinitelyPresentable_of_finitePresentation
    {P : MorphismProperty CommRingCat.{u}} (hP : ∀ {X Y : CommRingCat.{u}} (f : X ⟶ Y),
      P f → f.hom.FinitePresentation) :
    P ≤ MorphismProperty.isFinitelyPresentable.{u} CommRingCat.{u} :=
  fun _ _ f hf ↦ CommRingCat.isFinitelyPresentable_hom _ (hP f hf)

/-- Any object property of `CommAlgCat R` implying finite presentation consists of finitely
presentable objects. -/
lemma CommAlgCat.le_isFinitelyPresentable_of_finitePresentation (R : Type u) [CommRing R]
    {Q : ObjectProperty (CommAlgCat.{u} R)}
    (hQ : ∀ S : CommAlgCat.{u} R, Q S → RingHom.FinitePresentation (algebraMap R S)) :
    Q ≤ ObjectProperty.isFinitelyPresentable.{u} (CommAlgCat.{u} R) :=
  fun S hS ↦ CommAlgCat.finitePresentation_le_isFinitelyPresentable R S (hQ S hS)

/-- For any property `P` of ring homomorphisms implying finite presentation,
`ind (ind P) = ind P`. -/
lemma MorphismProperty.ind_ind_of_finitePresentation
    {P : MorphismProperty CommRingCat.{u}}
    (hP : ∀ {X Y : CommRingCat.{u}} (f : X ⟶ Y), P f → f.hom.FinitePresentation) :
    MorphismProperty.ind.{u} (MorphismProperty.ind.{u} P) = MorphismProperty.ind.{u} P :=
  MorphismProperty.ind_ind (CommRingCat.le_isFinitelyPresentable_of_finitePresentation hP)

/-- Composition stability of `MorphismProperty.ind P` for any property `P ≤ FinitePresentation`
that is stable under composition and cobase change and pre-ind-spreads (cancellation-free:
works for Regime 1 and Regime 2 properties alike). -/
lemma MorphismProperty.isStableUnderComposition_ind_of_finitePresentation
    {P : MorphismProperty CommRingCat.{u}}
    [P.IsStableUnderComposition] [P.IsStableUnderCobaseChange]
    [MorphismProperty.PreIndSpreads.{u} P]
    (hP : ∀ {X Y : CommRingCat.{u}} (f : X ⟶ Y), P f → f.hom.FinitePresentation) :
    (MorphismProperty.ind.{u} P).IsStableUnderComposition :=
  MorphismProperty.IsStableUnderComposition.ind_of_le_isFinitelyPresentable
    (CommRingCat.le_isFinitelyPresentable_of_finitePresentation hP)

/-- Base-change stability of `MorphismProperty.ind P` as a `RingHom.IsStableUnderBaseChange`
predicate, for any `P` stable under cobase change in `CommRingCat`. -/
lemma RingHom.isStableUnderBaseChange_of_ind
    {P : MorphismProperty CommRingCat.{u}} [P.IsStableUnderCobaseChange]
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hQ : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S),
      Q f ↔ MorphismProperty.ind.{u} P (CommRingCat.ofHom f)) :
    RingHom.IsStableUnderBaseChange Q := by
  intro R S R' S' _ _ _ _ _ _ _ _ _ _ _ hpush hRS
  rw [hQ] at hRS ⊢
  rw [← CommRingCat.isPushout_iff_isPushout] at hpush
  exact (inferInstance : (MorphismProperty.ind.{u} P).IsStableUnderCobaseChange).of_isPushout
    hpush.flip hRS

/-- If an isomorphism-closed property `Q` of `CommAlgCat R` is closed under `I`-indexed products,
then `Q` is closed under limits of shape `Discrete I`. -/
lemma CommAlgCat.isClosedUnderLimitsOfShape_discrete_of_pi (R : Type u) [CommRing R]
    (Q : ObjectProperty (CommAlgCat.{u} R)) [Q.IsClosedUnderIsomorphisms]
    (I : Type u) [Finite I]
    (hpi : ∀ (A : I → CommAlgCat.{u} R), (∀ i, Q (A i)) → Q (CommAlgCat.of R (∀ i, A i))) :
    Q.IsClosedUnderLimitsOfShape (Discrete I) where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have hA : Q (CommAlgCat.of R (∀ i, h.diag.obj ⟨i⟩)) := hpi _ fun i ↦ h.prop_diag_obj ⟨i⟩
    exact Q.prop_of_iso
      (h.isLimit.conePointsIsoOfNatIso
        (CommAlgCat.isLimitPiFan fun i ↦ h.diag.obj ⟨i⟩) Discrete.natIsoFunctor).symm hA

/-- Finite products of `ObjectProperty.ind Q` algebras are `ObjectProperty.ind Q` whenever `Q`
is closed under `Discrete I`-shaped limits. -/
lemma CommAlgCat.ind_pi (R : Type u) [CommRing R]
    (Q : ObjectProperty (CommAlgCat.{u} R)) [Q.IsClosedUnderIsomorphisms]
    {I : Type u} [Finite I] [Q.IsClosedUnderLimitsOfShape (Discrete I)]
    (A : I → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (hA : ∀ i, ObjectProperty.ind.{u} Q (.of R (A i))) :
    ObjectProperty.ind.{u} Q (.of R (∀ i, A i)) :=
  ObjectProperty.prop_of_isLimit (P := ObjectProperty.ind.{u} Q)
    (CommAlgCat.isLimitPiFan fun i ↦ CommAlgCat.of R (A i)) (fun ⟨i⟩ ↦ hA i)

end GenericInd

section FGColimitPresentation

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

namespace Subalgebra

instance : Nonempty {A : Subalgebra R S // A.FG} :=
  ⟨⊥, Subalgebra.fg_bot⟩

instance : IsDirected {A : Subalgebra R S // A.FG} (· ≤ ·) :=
  ⟨fun A B ↦ ⟨⟨A.val ⊔ B.val, A.property.sup B.property⟩,
    Subtype.coe_le_coe.mp le_sup_left, Subtype.coe_le_coe.mp le_sup_right⟩⟩

variable (R S) in
/-- The filtered diagram of the finitely generated subalgebras of an `R`-algebra `S`. -/
@[simps]
def fgDiag : {A : Subalgebra R S // A.FG} ⥤ CommAlgCat.{u} R where
  obj A := .of R A.val
  map h := CommAlgCat.ofHom (Subalgebra.inclusion (Subtype.coe_le_coe.mpr h.le))
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)

private def descFun (c : Cocone (fgDiag R S)) (x : S) : c.pt :=
  (c.ι.app ⟨Algebra.adjoin R {x}, fg_def.mpr ⟨{x}, Set.finite_singleton x, rfl⟩⟩).hom
    ⟨x, Algebra.self_mem_adjoin_singleton R x⟩

private lemma descFun_eq {c : Cocone (fgDiag R S)} (A : {A : Subalgebra R S // A.FG})
    {x : S} (hx : x ∈ A.val) :
    descFun c x = (c.ι.app A).hom ⟨x, hx⟩ := by
  have h : (⟨Algebra.adjoin R {x}, fg_def.mpr ⟨{x}, Set.finite_singleton x, rfl⟩⟩ :
      {A : Subalgebra R S // A.FG}) ≤ A :=
    Subtype.coe_le_coe.mp (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx))
  have key := congrArg (fun f ↦ f.hom ⟨x, Algebra.self_mem_adjoin_singleton R x⟩)
    (c.w (homOfLE h))
  exact key.symm

private def descAlgHom (c : Cocone (fgDiag R S)) : S →ₐ[R] c.pt where
  toFun := descFun c
  map_one' := by
    change descFun c 1 = 1
    rw [descFun_eq ⟨⊥, Subalgebra.fg_bot⟩ (one_mem _)]
    exact map_one _
  map_zero' := by
    change descFun c 0 = 0
    rw [descFun_eq ⟨⊥, Subalgebra.fg_bot⟩ (zero_mem _)]
    exact map_zero _
  map_mul' x y := by
    change descFun c (x * y) = descFun c x * descFun c y
    have hfg : (Algebra.adjoin R ({x, y} : Set S)).FG := fg_def.mpr ⟨_, Set.toFinite _, rfl⟩
    have hx : x ∈ Algebra.adjoin R ({x, y} : Set S) := Algebra.subset_adjoin (by simp)
    have hy : y ∈ Algebra.adjoin R ({x, y} : Set S) := Algebra.subset_adjoin (by simp)
    rw [descFun_eq ⟨_, hfg⟩ (mul_mem hx hy), descFun_eq ⟨_, hfg⟩ hx, descFun_eq ⟨_, hfg⟩ hy]
    exact map_mul (c.ι.app ⟨_, hfg⟩).hom ⟨x, hx⟩ ⟨y, hy⟩
  map_add' x y := by
    change descFun c (x + y) = descFun c x + descFun c y
    have hfg : (Algebra.adjoin R ({x, y} : Set S)).FG := fg_def.mpr ⟨_, Set.toFinite _, rfl⟩
    have hx : x ∈ Algebra.adjoin R ({x, y} : Set S) := Algebra.subset_adjoin (by simp)
    have hy : y ∈ Algebra.adjoin R ({x, y} : Set S) := Algebra.subset_adjoin (by simp)
    rw [descFun_eq ⟨_, hfg⟩ (add_mem hx hy), descFun_eq ⟨_, hfg⟩ hx, descFun_eq ⟨_, hfg⟩ hy]
    exact map_add (c.ι.app ⟨_, hfg⟩).hom ⟨x, hx⟩ ⟨y, hy⟩
  commutes' r := by
    change descFun c (algebraMap R S r) = algebraMap R c.pt r
    rw [descFun_eq ⟨⊥, Subalgebra.fg_bot⟩ (Subalgebra.algebraMap_mem _ r)]
    exact (c.ι.app _).hom.commutes r

variable (R S) in
/-- Every `R`-algebra `S` is the filtered colimit of its finitely generated subalgebras. -/
def fgColimitPresentation :
    ColimitPresentation {A : Subalgebra R S // A.FG} (CommAlgCat.of R S) where
  diag := fgDiag R S
  ι :=
    { app A := CommAlgCat.ofHom A.val.val
      naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl) }
  isColimit :=
    { desc c := CommAlgCat.ofHom (descAlgHom c)
      fac c A := CommAlgCat.hom_ext (AlgHom.ext fun x ↦ descFun_eq A x.property)
      uniq c m hm := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
        have key := congrArg (fun f ↦ f.hom ⟨x, Algebra.self_mem_adjoin_singleton R x⟩)
          (hm ⟨Algebra.adjoin R {x}, fg_def.mpr ⟨{x}, Set.finite_singleton x, rfl⟩⟩)
        exact key }

end Subalgebra

/-- If every finitely generated `R`-subalgebra of `S` satisfies a property `Q` on `CommAlgCat R`,
then `S` satisfies `ObjectProperty.ind Q` (Regime-2-compatible). -/
lemma CommAlgCat.ind_of_forall_fg (Q : ObjectProperty (CommAlgCat.{u} R))
    (h : ∀ A : Subalgebra R S, A.FG → Q (.of R A)) :
    ObjectProperty.ind.{u} Q (.of R S) :=
  ⟨{A : Subalgebra R S // A.FG}, inferInstance, inferInstance,
    Subalgebra.fgColimitPresentation R S, fun A ↦ h A.val A.property⟩

end FGColimitPresentation
