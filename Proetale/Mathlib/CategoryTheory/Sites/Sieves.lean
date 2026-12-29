import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Sites.Sieves.Basic
import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
import Mathlib.CategoryTheory.Sites.Sieves.Presieve

namespace CategoryTheory

variable {C : Type*} [Category C]

lemma Presieve.uncurry_sup {X : C} (R S : Presieve X) :
    (R ⊔ S).uncurry = R.uncurry ∪ S.uncurry := rfl

lemma Presieve.uncurry_inf {X : C} (R S : Presieve X) :
    (R ⊓ S).uncurry = R.uncurry ∩ S.uncurry := rfl

@[simp]
lemma Presieve.map_comp {C D E : Type*} [Category* C] [Category* D]
    [Category* E] (F : C ⥤ D) (G : D ⥤ E) {X : C} (R : Presieve X) :
    R.map (F ⋙ G) = (R.map F).map G := by
  refine le_antisymm ?_ ?_
  · rw [Presieve.map_le_iff_le_functorPullback]
    intro Y f hf
    apply Presieve.map_map
    apply Presieve.map_map
    exact hf
  · rw [Presieve.map_le_iff_le_functorPullback, Presieve.map_le_iff_le_functorPullback]
    intro Y f hf
    apply Presieve.map_map
    exact hf

lemma Presieve.map_functorPullback_of_forall_exists
    {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X : C}
    (R : Presieve (F.obj X)) [F.Full]
    (H : ∀ ⦃Y : D⦄ (f : Y ⟶ F.obj X), ∃ (Z : C) (g : Z ⟶ X) (e : F.obj Z = Y),
      F.map g = eqToHom e ≫ f) :
    Presieve.map F (Presieve.functorPullback F R) = R := by
  refine le_antisymm ?_ ?_
  · rw [Presieve.map_le_iff_le_functorPullback]
  · intro Y f hf
    obtain ⟨Z, g, rfl, hg⟩ := H f
    rw [Presieve.map_iff]
    use Z, rfl, g
    simpa [Presieve.functorPullback_mem, hg, and_true]

lemma Presieve.IsSheafFor.of_le {C : Type*} [Category* C]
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
    rw [← comp_apply, ← F.map_comp, ← op_comp, ← heq, op_comp, F.map_comp,
      comp_apply, h₁.valid_glue _ _ hv', Presieve.FamilyOfElements.restrict,
      hx _ _ (hle _ _ hv') hj heq]

lemma Presieve.IsSeparatedFor.of_le {C : Type*} [Category* C]
    {F : Cᵒᵖ ⥤ Type*} {X : C} {R R' : Presieve X} (h : Presieve.IsSeparatedFor F R)
    (hle : R ≤ R') :
    Presieve.IsSeparatedFor F R' := fun x t₁ t₂ ht₁ ht₂ ↦
  h (x.restrict hle) t₁ t₂ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

end CategoryTheory
