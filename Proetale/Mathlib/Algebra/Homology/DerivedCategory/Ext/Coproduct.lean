/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.Product

/-!
# Transport and coproduct vanishing for `Ext`-groups

This file provides general homological helpers for `Ext`-groups in an abelian category:

- `CategoryTheory.Abelian.Ext.subsingleton_of_iso` and `CategoryTheory.Abelian.Ext.precompAddEquiv`:
  transport of `Ext`-groups along an isomorphism in the first argument.
- `CategoryTheory.Abelian.Ext.comp_eq_zero_of_isIso_sigmaDesc`: if an `Ext`-class vanishes
  after precomposition with the components of a finite coproduct decomposition, it vanishes
  after precomposition with the map itself.
- `CategoryTheory.subsingleton_ext_coproduct_one` and `CategoryTheory.subsingleton_ext_coproduct`:
  vanishing of `Ext`-groups out of each summand in a range of positive degrees implies
  vanishing out of the coproduct in the same range.
-/

universe w t v u

open CategoryTheory Limits Abelian

namespace CategoryTheory

section ExtTransport

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace Abelian.Ext

/-- `Subsingleton` of `Ext`-groups transports along isomorphisms in the first argument. -/
lemma subsingleton_of_iso {X X' Y : C} (e : X ≅ X') (n : ℕ)
    (h : Subsingleton (Ext X Y n)) : Subsingleton (Ext X' Y n) := by
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  have h0 : (mk₀ e.hom).comp ξ (zero_add n) = 0 := h.elim _ _
  calc ξ = (mk₀ (𝟙 X')).comp ξ (zero_add n) := (mk₀_id_comp ξ).symm
    _ = (mk₀ e.inv).comp ((mk₀ e.hom).comp ξ (zero_add n)) (zero_add n) := by
        rw [mk₀_comp_mk₀_assoc, Iso.inv_hom_id]
    _ = 0 := by rw [h0, comp_zero]

/-- Precomposition with (the degree zero class of) an isomorphism, as an additive
equivalence of `Ext`-groups. -/
noncomputable def precompAddEquiv {X X' : C} (e : X ≅ X') (Y : C) (n : ℕ) :
    Ext X' Y n ≃+ Ext X Y n where
  toFun ξ := (mk₀ e.hom).comp ξ (zero_add n)
  invFun ξ := (mk₀ e.inv).comp ξ (zero_add n)
  left_inv ξ := by dsimp only; rw [mk₀_comp_mk₀_assoc, Iso.inv_hom_id, mk₀_id_comp]
  right_inv ξ := by dsimp only; rw [mk₀_comp_mk₀_assoc, Iso.hom_inv_id, mk₀_id_comp]
  map_add' ξ ξ' := comp_add _ _ _ _

/-- Postcomposition with (the degree zero class of) an isomorphism is a bijection on
`Ext`-groups. -/
lemma bijective_comp_mk₀ {Z B B' : C} (w : B ⟶ B') [IsIso w] (m : ℕ) :
    Function.Bijective (fun x : Ext Z B m ↦ x.comp (mk₀ w) (add_zero m)) := by
  constructor
  · intro x y hxy
    have h := congrArg (fun t : Ext Z B' m ↦ t.comp (mk₀ (inv w)) (add_zero m)) hxy
    simpa only [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, IsIso.hom_inv_id, comp_mk₀_id] using h
  · intro y
    refine ⟨y.comp (mk₀ (inv w)) (add_zero m), ?_⟩
    simp only [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, IsIso.inv_hom_id, comp_mk₀_id]

/-- If a finite family `j k : A k ⟶ W` induces an isomorphism `∐ A ≅ W` and an `Ext`-class
`ξ : Ext U Y n` vanishes after precomposition with every `j k ≫ q`, then it vanishes after
precomposition with `q : W ⟶ U`. -/
lemma comp_eq_zero_of_isIso_sigmaDesc {ι : Type t} [Finite ι]
    {A : ι → C} [HasCoproduct A] [HasBiproduct A] {W U Y : C} (q : W ⟶ U) (j : ∀ k, A k ⟶ W)
    [IsIso (Sigma.desc j)] (n : ℕ) (ξ : Ext U Y n)
    (hcomp : ∀ k, (mk₀ (j k ≫ q)).comp ξ (zero_add n) = 0) :
    (mk₀ q).comp ξ (zero_add n) = 0 := by
  classical
  cases nonempty_fintype ι
  let d : (⨁ A) ⟶ W := (biproduct.isoCoproduct A).hom ≫ Sigma.desc j
  have : IsIso d := inferInstance
  have hdk : ∀ k, biproduct.ι A k ≫ d = j k := fun k ↦ by
    dsimp only [d]
    rw [biproduct.isoCoproduct_hom, biproduct.ι_desc_assoc, Sigma.ι_comp_desc]
  set η := (mk₀ d).comp ((mk₀ q).comp ξ (zero_add n)) (zero_add n) with hη
  have hcomps : ∀ k, (mk₀ (biproduct.ι A k)).comp η (zero_add n) = 0 := fun k ↦ by
    rw [hη, mk₀_comp_mk₀_assoc, hdk k, mk₀_comp_mk₀_assoc]
    exact hcomp k
  have hη0 : η = 0 := by
    refine (biproductAddEquiv (biproduct.isBilimit A) Y n).injective ?_
    rw [map_zero]
    funext k
    exact hcomps k
  have hfin : (mk₀ (inv d)).comp η (zero_add n) = (mk₀ q).comp ξ (zero_add n) := by
    rw [hη, mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, mk₀_id_comp]
  rw [← hfin, hη0, comp_zero]

end Abelian.Ext

end ExtTransport

section ExtCoproduct

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]

/-- If all `Ext¹ (A i) B` vanish, then `Ext¹ (∐ A) B` vanishes. -/
lemma subsingleton_ext_coproduct_one {ι : Type t} (A : ι → C) [HasCoproduct A] (B : C)
    (h : ∀ i, Subsingleton (Ext (A i) B 1)) : Subsingleton (Ext (∐ A) B 1) := by
  let S : ShortComplex C := ShortComplex.mk (Injective.ι B) (cokernel.π (Injective.ι B))
    (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hinj : Injective S.X₂ := inferInstanceAs (Injective (Injective.under B))
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨η, hη⟩ := Ext.covariant_sequence_exact₁ _ hS ξ (Ext.eq_zero_of_injective _) rfl
  obtain ⟨s, rfl⟩ : ∃ s, Ext.mk₀ s = η := ⟨_, Ext.mk₀_homEquiv₀_apply η⟩
  -- The degree zero class `s : ∐ A ⟶ S.X₃` lifts componentwise through `S.g`.
  have hlift : ∀ i, ∃ tᵢ : A i ⟶ S.X₂, tᵢ ≫ S.g = Limits.Sigma.ι A i ≫ s := by
    intro i
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS
      (Ext.mk₀ (Limits.Sigma.ι A i ≫ s)) rfl ((h i).elim _ _)
    obtain ⟨tᵢ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
    rw [Ext.mk₀_comp_mk₀] at hx₂
    exact ⟨tᵢ, (Ext.mk₀_bijective _ _).1 hx₂⟩
  choose lift hlift using hlift
  have hfac : s = Limits.Sigma.desc lift ≫ S.g :=
    Limits.Sigma.hom_ext _ _ fun i ↦ by rw [Limits.Sigma.ι_comp_desc_assoc, hlift i]
  rw [← hη, hfac, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), hS.comp_extClass, Ext.comp_zero]

/-- Vanishing of `Ext`-groups out of the components of a coproduct in a range of positive
degrees implies vanishing of the `Ext`-groups out of the coproduct in the same range.
This is proved by a dimension shifting induction on the bound of the range. -/
lemma subsingleton_ext_coproduct {ι : Type t} (A : ι → C) [HasCoproduct A] (n : ℕ) :
    ∀ (B : C), (∀ (i : ι) (q : ℕ), 0 < q → q ≤ n + 1 → Subsingleton (Ext (A i) B q)) →
      ∀ (q : ℕ), 0 < q → q ≤ n + 1 → Subsingleton (Ext (∐ A) B q) := by
  induction n with
  | zero =>
    intro B hB q hq hq'
    obtain rfl : q = 1 := le_antisymm hq' hq
    exact subsingleton_ext_coproduct_one A B fun i ↦ hB i 1 one_pos le_rfl
  | succ n IH =>
    intro B hB q hq hq'
    obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq).symm⟩
    obtain rfl | hq0 := Nat.eq_zero_or_pos q
    · exact subsingleton_ext_coproduct_one A B fun i ↦ hB i 1 one_pos (by omega)
    let S : ShortComplex C := ShortComplex.mk (Injective.ι B) (cokernel.π (Injective.ι B))
      (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have hinj : Injective S.X₂ := inferInstanceAs (Injective (Injective.under B))
    -- The componentwise vanishing transfers to the cokernel `S.X₃` with bound lowered by one.
    have hQ : ∀ (i : ι) (q' : ℕ), 0 < q' → q' ≤ n + 1 → Subsingleton (Ext (A i) S.X₃ q') := by
      intro i q' hq' hq''
      refine subsingleton_of_forall_eq 0 fun χ ↦ ?_
      obtain ⟨q', rfl⟩ : ∃ m, q' = m + 1 := ⟨q' - 1, (Nat.succ_pred_eq_of_pos hq').symm⟩
      obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS χ rfl
        ((hB i (q' + 1 + 1) (by omega) (by omega)).elim _ _)
      rw [← hx₂, Ext.eq_zero_of_injective x₂, Ext.zero_comp]
    refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
    obtain ⟨η, hη⟩ := Ext.covariant_sequence_exact₁ _ hS ξ (Ext.eq_zero_of_injective _) rfl
    rw [← hη, (IH S.X₃ hQ q hq0 (by omega)).elim η 0, Ext.zero_comp]

end ExtCoproduct

end CategoryTheory
