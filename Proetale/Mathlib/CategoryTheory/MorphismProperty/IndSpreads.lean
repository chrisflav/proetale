/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.CategoryTheory.MorphismProperty.Ind

/-!
# Ind spreads
-/


universe s t w' w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] (P : MorphismProperty C)

namespace MorphismProperty

/-- If two finitely presented morphisms `u : D.obj j₀ ⟶ B₀` and `v : D.obj j₀ ⟶ C₀` have
pushouts along `c.ι.app j₀ : D.obj j₀ ⟶ c.pt` that become isomorphic under `c.pt`, then their
pushouts already become isomorphic under `D.obj k.right` at some finite stage `k : Under j₀`. -/
lemma exists_iso_pushout_of_isFinitelyPresentable
    {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ C}
    {c : Cocone D} (hc : IsColimit c) [HasPushouts C]
    {j₀ : J} {B₀ C₀ : C} {u : D.obj j₀ ⟶ B₀} {v : D.obj j₀ ⟶ C₀}
    (hu : isFinitelyPresentable.{w} C u) (hv : isFinitelyPresentable.{w} C v)
    {B C' : C} {pB : c.pt ⟶ B} {qB : B₀ ⟶ B} {pC : c.pt ⟶ C'} {qC : C₀ ⟶ C'}
    (hB : IsPushout (c.ι.app j₀) u pB qB) (hC : IsPushout (c.ι.app j₀) v pC qC)
    (e : B ≅ C') (he : pB ≫ e.hom = pC) :
    ∃ (k : CategoryTheory.Under j₀)
      (e' : pushout (D.map k.hom) u ≅ pushout (D.map k.hom) v),
      pushout.inl (D.map k.hom) u ≫ e'.hom = pushout.inl (D.map k.hom) v := by
  have he_inv : pC ≫ e.inv = pB := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  let DB : CategoryTheory.Under j₀ ⥤ C :=
    (CategoryTheory.Under.post D ⋙ CategoryTheory.Under.pushout u) ⋙ CategoryTheory.Under.forget _
  let cB₀ : Cocone DB :=
    (CategoryTheory.Under.pushout u ⋙ CategoryTheory.Under.forget _).mapCocone (c.underPost j₀)
  let cB : Cocone DB := cB₀.extend hB.isoPushout.inv
  let hcB : IsColimit cB := IsColimit.extendIso _ (isColimitOfPreserves _ (hc.underPost j₀))
  let DC : CategoryTheory.Under j₀ ⥤ C :=
    (CategoryTheory.Under.post D ⋙ CategoryTheory.Under.pushout v) ⋙ CategoryTheory.Under.forget _
  let cC₀ : Cocone DC :=
    (CategoryTheory.Under.pushout v ⋙ CategoryTheory.Under.forget _).mapCocone (c.underPost j₀)
  let cC : Cocone DC := cC₀.extend hC.isoPushout.inv
  let hcC : IsColimit cC := IsColimit.extendIso _ (isColimitOfPreserves _ (hc.underPost j₀))
  have hcB_inl (k : CategoryTheory.Under j₀) :
      pushout.inl (D.map k.hom) u ≫ cB.ι.app k = c.ι.app k.right ≫ pB := by
    simp [cB, cB₀]
  have hcB_inr (k : CategoryTheory.Under j₀) :
      pushout.inr (D.map k.hom) u ≫ cB.ι.app k = qB := by
    simp [cB, cB₀]
  have hcC_inl (k : CategoryTheory.Under j₀) :
      pushout.inl (D.map k.hom) v ≫ cC.ι.app k = c.ι.app k.right ≫ pC := by
    simp [cC, cC₀]
  have hcC_inr (k : CategoryTheory.Under j₀) :
      pushout.inr (D.map k.hom) v ≫ cC.ι.app k = qC := by
    simp [cC, cC₀]
  have hDB_inl {k l : CategoryTheory.Under j₀} (a : k ⟶ l) :
      pushout.inl (D.map k.hom) u ≫ DB.map a = D.map a.right ≫ pushout.inl (D.map l.hom) u := by
    simp [DB, CategoryTheory.Under.post, CategoryTheory.Under.pushout]
  have hDB_inr {k l : CategoryTheory.Under j₀} (a : k ⟶ l) :
      pushout.inr (D.map k.hom) u ≫ DB.map a = pushout.inr (D.map l.hom) u := by
    simp [DB, CategoryTheory.Under.post, CategoryTheory.Under.pushout]
  have hDC_inl {k l : CategoryTheory.Under j₀} (a : k ⟶ l) :
      pushout.inl (D.map k.hom) v ≫ DC.map a = D.map a.right ≫ pushout.inl (D.map l.hom) v := by
    simp [DC, CategoryTheory.Under.post, CategoryTheory.Under.pushout]
  have hDC_inr {k l : CategoryTheory.Under j₀} (a : k ⟶ l) :
      pushout.inr (D.map k.hom) v ≫ DC.map a = pushout.inr (D.map l.hom) v := by
    simp [DC, CategoryTheory.Under.post, CategoryTheory.Under.pushout]
  let sB : (Functor.const (CategoryTheory.Under j₀)).obj (D.obj j₀) ⟶ DB :=
    { app k := D.map k.hom ≫ pushout.inl (D.map k.hom) u
      naturality k l a := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
          hDB_inl, ← Functor.map_comp_assoc, CategoryTheory.Under.w] }
  let sC : (Functor.const (CategoryTheory.Under j₀)).obj (D.obj j₀) ⟶ DC :=
    { app k := D.map k.hom ≫ pushout.inl (D.map k.hom) v
      naturality k l a := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
          hDC_inl, ← Functor.map_comp_assoc, CategoryTheory.Under.w] }
  have hsB (k : CategoryTheory.Under j₀) : sB.app k ≫ cB.ι.app k = u ≫ qB := by
    simp only [sB, Category.assoc, hcB_inl, c.w_assoc, hB.w]
  have hsC (k : CategoryTheory.Under j₀) : sC.app k ≫ cC.ι.app k = v ≫ qC := by
    simp only [sC, Category.assoc, hcC_inl, c.w_assoc, hC.w]
  obtain ⟨k₁, α₁, hα₁u, hα₁c⟩ :=
    exists_hom_of_isFinitelyPresentable hcC hu sC (qB ≫ e.hom) fun k ↦ by
      rw [hsC, hC.w.symm, ← he, ← Category.assoc, hB.w, Category.assoc]
  obtain ⟨k₂, β₂, hβ₂v, hβ₂c⟩ :=
    exists_hom_of_isFinitelyPresentable hcB hv sB (qC ≫ e.inv) fun k ↦ by
      rw [hsB, hB.w.symm, ← he_inv, ← Category.assoc, hC.w, Category.assoc]
  let k₃ : CategoryTheory.Under j₀ := IsFiltered.max k₁ k₂
  let α₃ : B₀ ⟶ DC.obj k₃ := α₁ ≫ DC.map (IsFiltered.leftToMax k₁ k₂)
  let β₃ : C₀ ⟶ DB.obj k₃ := β₂ ≫ DB.map (IsFiltered.rightToMax k₁ k₂)
  have hα₃u : u ≫ α₃ = D.map k₃.hom ≫ pushout.inl (D.map k₃.hom) v := by
    simp only [α₃, ← Category.assoc, hα₁u]
    simpa [sC] using (sC.naturality (IsFiltered.leftToMax k₁ k₂)).symm
  have hβ₃v : v ≫ β₃ = D.map k₃.hom ≫ pushout.inl (D.map k₃.hom) u := by
    simp only [β₃, ← Category.assoc, hβ₂v]
    simpa [sB] using (sB.naturality (IsFiltered.rightToMax k₁ k₂)).symm
  have hα₃c : α₃ ≫ cC.ι.app k₃ = qB ≫ e.hom := by
    simp [α₃, hα₁c]
  have hβ₃c : β₃ ≫ cB.ι.app k₃ = qC ≫ e.inv := by
    simp [β₃, hβ₂c]
  let f₃ : pushout (D.map k₃.hom) u ⟶ pushout (D.map k₃.hom) v :=
    pushout.desc (pushout.inl (D.map k₃.hom) v) α₃ hα₃u.symm
  let g₃ : pushout (D.map k₃.hom) v ⟶ pushout (D.map k₃.hom) u :=
    pushout.desc (pushout.inl (D.map k₃.hom) u) β₃ hβ₃v.symm
  have hf₃c : f₃ ≫ cC.ι.app k₃ = cB.ι.app k₃ ≫ e.hom := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, hcC_inl, ← Category.assoc, hcB_inl, Category.assoc, he]
    · rw [pushout.inr_desc_assoc, hα₃c, ← Category.assoc, hcB_inr]
  have hg₃c : g₃ ≫ cB.ι.app k₃ = cC.ι.app k₃ ≫ e.inv := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, hcB_inl, ← Category.assoc, hcC_inl, Category.assoc, he_inv]
    · rw [pushout.inr_desc_assoc, hβ₃c, ← Category.assoc, hcC_inr]
  have : Nonempty (CategoryTheory.Under j₀) := ⟨CategoryTheory.Under.mk (𝟙 j₀)⟩
  have : IsFinitelyPresentable.{w} (CategoryTheory.Under.mk u) := hu
  have : IsFinitelyPresentable.{w} (CategoryTheory.Under.mk v) := hv
  let hcB' := Under.isColimitLiftCocone DB sB cB (u ≫ qB) hsB hcB
  let hcC' := Under.isColimitLiftCocone DC sC cC (v ≫ qC) hsC hcC
  obtain ⟨k₄, w₁, w₁', hw₁⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (X := CategoryTheory.Under.mk u) hcB'
    (CategoryTheory.Under.homMk (α₃ ≫ g₃) (by
      change u ≫ α₃ ≫ g₃ = sB.app k₃
      rw [← Category.assoc, hα₃u, Category.assoc, pushout.inl_desc]))
    (CategoryTheory.Under.homMk (pushout.inr (D.map k₃.hom) u) (by
      change u ≫ pushout.inr (D.map k₃.hom) u = sB.app k₃
      exact pushout.condition.symm))
    (by
      ext
      dsimp [Under.liftCocone]
      rw [Category.assoc, hg₃c, ← Category.assoc, hα₃c, Category.assoc, e.hom_inv_id,
        Category.comp_id, hcB_inr])
  let k₄' : CategoryTheory.Under j₀ := IsFiltered.coeq w₁ w₁'
  let wB : k₃ ⟶ k₄' := w₁ ≫ IsFiltered.coeqHom w₁ w₁'
  have hwB : (α₃ ≫ g₃) ≫ DB.map wB = pushout.inr (D.map k₃.hom) u ≫ DB.map wB := by
    have h := congrArg (fun m ↦ m.right ≫ DB.map (IsFiltered.coeqHom w₁ w₁')) hw₁
    dsimp [Under.lift] at h
    simpa only [Category.assoc, ← Functor.map_comp, ← IsFiltered.coeq_condition w₁ w₁'] using h
  obtain ⟨k₅, w₂, w₂', hw₂⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (X := CategoryTheory.Under.mk v) hcC'
    (CategoryTheory.Under.homMk (β₃ ≫ f₃) (by
      change v ≫ β₃ ≫ f₃ = sC.app k₃
      rw [← Category.assoc, hβ₃v, Category.assoc, pushout.inl_desc]))
    (CategoryTheory.Under.homMk (pushout.inr (D.map k₃.hom) v) (by
      change v ≫ pushout.inr (D.map k₃.hom) v = sC.app k₃
      exact pushout.condition.symm))
    (by
      ext
      dsimp [Under.liftCocone]
      rw [Category.assoc, hf₃c, ← Category.assoc, hβ₃c, Category.assoc, e.inv_hom_id,
        Category.comp_id, hcC_inr])
  let k₅' : CategoryTheory.Under j₀ := IsFiltered.coeq w₂ w₂'
  let wC : k₃ ⟶ k₅' := w₂ ≫ IsFiltered.coeqHom w₂ w₂'
  have hwC : (β₃ ≫ f₃) ≫ DC.map wC = pushout.inr (D.map k₃.hom) v ≫ DC.map wC := by
    have h := congrArg (fun m ↦ m.right ≫ DC.map (IsFiltered.coeqHom w₂ w₂')) hw₂
    dsimp [Under.lift] at h
    simpa only [Category.assoc, ← Functor.map_comp, ← IsFiltered.coeq_condition w₂ w₂'] using h
  let m : CategoryTheory.Under j₀ := IsFiltered.max k₄' k₅'
  let a : k₄' ⟶ m := IsFiltered.leftToMax k₄' k₅'
  let b : k₅' ⟶ m := IsFiltered.rightToMax k₄' k₅'
  let k : CategoryTheory.Under j₀ := IsFiltered.coeq (wB ≫ a) (wC ≫ b)
  let eqh : m ⟶ k := IsFiltered.coeqHom (wB ≫ a) (wC ≫ b)
  let w : k₃ ⟶ k := (wB ≫ a) ≫ eqh
  have hw_eq : w = (wC ≫ b) ≫ eqh := IsFiltered.coeq_condition (wB ≫ a) (wC ≫ b)
  have hαw : u ≫ (α₃ ≫ DC.map w) = D.map k.hom ≫ pushout.inl (D.map k.hom) v := by
    rw [← Category.assoc, hα₃u, Category.assoc, hDC_inl, ← Functor.map_comp_assoc,
      CategoryTheory.Under.w]
  have hβw : v ≫ (β₃ ≫ DB.map w) = D.map k.hom ≫ pushout.inl (D.map k.hom) u := by
    rw [← Category.assoc, hβ₃v, Category.assoc, hDB_inl, ← Functor.map_comp_assoc,
      CategoryTheory.Under.w]
  let f : pushout (D.map k.hom) u ⟶ pushout (D.map k.hom) v :=
    pushout.desc (pushout.inl (D.map k.hom) v) (α₃ ≫ DC.map w) hαw.symm
  let g : pushout (D.map k.hom) v ⟶ pushout (D.map k.hom) u :=
    pushout.desc (pushout.inl (D.map k.hom) u) (β₃ ≫ DB.map w) hβw.symm
  have hDBf : (DB.map w : pushout (D.map k₃.hom) u ⟶ pushout (D.map k.hom) u) ≫ f =
      f₃ ≫ DC.map w := by
    refine pushout.hom_ext (f := D.map k₃.hom) (g := u) ?_ ?_
    · rw [← Category.assoc, hDB_inl, Category.assoc, pushout.inl_desc, pushout.inl_desc_assoc,
        hDC_inl]
    · rw [← Category.assoc, hDB_inr, pushout.inr_desc, pushout.inr_desc_assoc]
  have hDCg : (DC.map w : pushout (D.map k₃.hom) v ⟶ pushout (D.map k.hom) v) ≫ g =
      g₃ ≫ DB.map w := by
    refine pushout.hom_ext (f := D.map k₃.hom) (g := v) ?_ ?_
    · rw [← Category.assoc, hDC_inl, Category.assoc, pushout.inl_desc, pushout.inl_desc_assoc,
        hDB_inl]
    · rw [← Category.assoc, hDC_inr, pushout.inr_desc, pushout.inr_desc_assoc]
  have hfg : f ≫ g = 𝟙 (pushout (D.map k.hom) u) := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
    · rw [pushout.inr_desc_assoc, Category.assoc, hDCg, ← Category.assoc]
      have h1 : (α₃ ≫ g₃) ≫ DB.map w = pushout.inr (D.map k₃.hom) u ≫ DB.map w := by
        simp only [w, Functor.map_comp, ← Category.assoc, hwB]
      rw [h1, hDB_inr, Category.comp_id]
  have hgf : g ≫ f = 𝟙 (pushout (D.map k.hom) v) := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
    · rw [pushout.inr_desc_assoc, Category.assoc, hDBf, ← Category.assoc]
      have h1 : (β₃ ≫ f₃) ≫ DC.map w = pushout.inr (D.map k₃.hom) v ≫ DC.map w := by
        simp only [hw_eq, Functor.map_comp, ← Category.assoc, hwC]
      rw [h1, hDC_inr, Category.comp_id]
  exact ⟨k, ⟨f, g, hfg, hgf⟩, pushout.inl_desc _ _ _⟩

lemma PreIndSpreads.inf (Q : MorphismProperty C) [HasPushouts C]
    [PreIndSpreads.{w} P] [PreIndSpreads.{w} Q]
    [P.IsStableUnderCobaseChange] [Q.IsStableUnderCobaseChange]
    [P.RespectsIso] [Q.RespectsIso]
    (hP : P ≤ isFinitelyPresentable.{w} C) (hQ : Q ≤ isFinitelyPresentable.{w} C) :
    PreIndSpreads.{w} (P ⊓ Q) where
  exists_isPushout {J} _ _ D c hc T f hf := by
    obtain ⟨j₁, T'₁, f'₁, g₁, hpo₁, hf₁⟩ := P.exists_isPushout_of_isFiltered hc f hf.1
    obtain ⟨j₂, T'₂, f'₂, g₂, hpo₂, hf₂⟩ := Q.exists_isPushout_of_isFiltered hc f hf.2
    let j₀ : J := IsFiltered.max j₁ j₂
    let u : D.obj j₀ ⟶ pushout (D.map (IsFiltered.leftToMax j₁ j₂)) f'₁ := pushout.inl _ _
    let v : D.obj j₀ ⟶ pushout (D.map (IsFiltered.rightToMax j₁ j₂)) f'₂ := pushout.inl _ _
    have huP : P u := P.pushout_inl _ _ hf₁
    have hvQ : Q v := Q.pushout_inl _ _ hf₂
    let d₁ : pushout (D.map (IsFiltered.leftToMax j₁ j₂)) f'₁ ⟶ T :=
      pushout.desc (c.ι.app j₀ ≫ f) g₁ (by simp only [j₀, c.w_assoc, hpo₁.w])
    let d₂ : pushout (D.map (IsFiltered.rightToMax j₁ j₂)) f'₂ ⟶ T :=
      pushout.desc (c.ι.app j₀ ≫ f) g₂ (by simp only [j₀, c.w_assoc, hpo₂.w])
    have hpo_u : IsPushout (c.ι.app j₀) u f d₁ :=
      IsPushout.of_left (by simpa only [j₀, c.w, d₁, pushout.inr_desc] using hpo₁)
        (by simp [u, d₁]) (IsPushout.of_hasPushout _ _)
    have hpo_v : IsPushout (c.ι.app j₀) v f d₂ :=
      IsPushout.of_left (by simpa only [j₀, c.w, d₂, pushout.inr_desc] using hpo₂)
        (by simp [v, d₂]) (IsPushout.of_hasPushout _ _)
    obtain ⟨k, e', he'⟩ := exists_iso_pushout_of_isFinitelyPresentable hc (hP _ huP) (hQ _ hvQ)
      hpo_u hpo_v (Iso.refl T) (Category.comp_id f)
    have hPk : P (pushout.inl (D.map k.hom) u) := P.pushout_inl _ _ huP
    have hQk : Q (pushout.inl (D.map k.hom) u) := by
      have : Q (pushout.inl (D.map k.hom) v) := Q.pushout_inl _ _ hvQ
      rw [← he'] at this
      exact (Q.cancel_right_of_respectsIso _ e'.hom).mp this
    refine ⟨k.right, pushout (D.map k.hom) u, pushout.inl (D.map k.hom) u,
      pushout.desc (c.ι.app k.right ≫ f) d₁ (by simp only [c.w_assoc, hpo_u.w]), ?_, hPk, hQk⟩
    exact IsPushout.of_left (by simpa only [c.w, pushout.inr_desc] using hpo_u) (by simp)
      (IsPushout.of_hasPushout _ _)

variable {P} in
/-- If `C` has an initial object `S` such that every `P`-morphism `X ⟶ Y` descends to
a P-morphism `X' ⟶ Y'` with `X'` finitely presented over `S`, then `P` pre-ind-spreads. -/
lemma PreIndSpreads.of_isInitial [HasPushouts C] [P.IsStableUnderCobaseChange]
    {S : C} (h : IsInitial S)
    (H : ∀ ⦃X Y : C⦄ ⦃f : X ⟶ Y⦄, P f →
      ∃ (X' Y' : C) (u : X' ⟶ X) (v : Y' ⟶ Y) (f' : X' ⟶ Y'),
        isFinitelyPresentable.{w} C (h.to X') ∧ P f' ∧ IsPushout u f' f v) :
    PreIndSpreads.{w} P where
  exists_isPushout {J _ _ D} c hc Z f hf := by
    obtain ⟨X', Y', u, v, f', hX', hf', H⟩ := H hf
    let s : (Functor.const J).obj S ⟶ D :=
      { app j := h.to _
        naturality _ _ _ := h.hom_ext _ _ }
    obtain ⟨j, q, hgq, rfl⟩ := MorphismProperty.exists_hom_of_isFinitelyPresentable hc hX' s u
      fun j ↦ h.hom_ext _ _
    exact ⟨j, pushout f' q, pushout.inr _ _, pushout.desc v (c.ι.app j ≫ f) (by simp [← H.w]),
      .of_left (by simpa) (by simp) (IsPushout.of_hasPushout f' q).flip, P.pushout_inr _ _ hf'⟩

lemma PreIndSpreads.of_univLE [UnivLE.{w, w'}] [PreIndSpreads.{w'} P] :
    PreIndSpreads.{w} P where
  exists_isPushout {J} _ _ D c hc T f hf := by
    have : Small.{w'} J := UnivLE.small J
    have : EssentiallySmall.{w'} J := essentiallySmall_of_small_of_locallySmall J
    let e := equivSmallModel.{w'} J
    let D' := e.inverse ⋙ D
    let c' : Cocone D' := c.whisker e.inverse
    have hc' : IsColimit c' :=
      (Functor.Final.isColimitWhiskerEquiv e.inverse c).symm hc
    have : IsFiltered (SmallModel.{w'} J) := IsFiltered.of_equivalence e
    obtain ⟨j', T', f', g, hpb, hf'⟩ := P.exists_isPushout_of_isFiltered hc' f hf
    exact ⟨e.inverse.obj j', T', f', g, hpb, hf'⟩

/--
- Given a `colim Dᵢ`-morphism `f : A = colim Dᵢ ⨿_[Dᵢ] A' ⟶ colim Dᵢ ⨿_[Dⱼ] B' = B`
  where `A' ⟶ Dᵢ` and `B' ⟶ Dⱼ` satisfiy `P`, there exists
  `k ≥ i` and `k ≥ j` and a diagram
  ```
  A <--------------- Dₖ ⨿_[Dᵢ] A'
  |                      |
  f                      f'
  |                      |
  v                      v
  B <--------------- Dₖ ⨿_[Dⱼ] B'
  ```.
-/
class IndSpreads (P : MorphismProperty C) : Prop extends PreIndSpreads.{w} P where
  exists_isPushout_of_hom {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ C}
    (c : Cocone D) (_ : IsColimit c)
    {A B A' B' : C} (f : A ⟶ B) (pA : c.pt ⟶ A) (pB : c.pt ⟶ B) (_hf : pA ≫ f = pB)
    {jA jB : J} (qA : A' ⟶ A) (qB : B' ⟶ B) (gA : D.obj jA ⟶ A') (gB : D.obj jB ⟶ B')
    (hA : IsPushout (c.ι.app jA) gA pA qA) (hB : IsPushout (c.ι.app jB) gB pB qB) :
    P gA → P gB →
    ∃ (j : J) (tA : jA ⟶ j) (tB : jB ⟶ j) (PA PB : C) (PA₁ : D.obj j ⟶ PA) (PA₂ : A' ⟶ PA)
      (PB₁ : D.obj j ⟶ PB) (PB₂ : B' ⟶ PB) (hPA : IsPushout (D.map tA) gA PA₁ PA₂)
      (hPB : IsPushout (D.map tB) gB PB₁ PB₂) (f' : PA ⟶ PB),
      PA₁ ≫ f' = PB₁ ∧
      hPA.desc (c.ι.app j ≫ pA) qA (by simp [hA.w]) ≫ f =
        f' ≫ hPB.desc (c.ι.app j ≫ pB) qB (by simp [hB.w])

alias exists_isPushout_of_isFiltered_of_hom := IndSpreads.exists_isPushout_of_hom

/-- If `f : X ⟶ Y` is `ind P` and `g : Y ⟶ Z` satisfies `P`, then `f ≫ g : X ⟶ Z` is `ind P`.

This is the key step in showing that `ind P` is stable under composition: it descends `g` to a
finite stage of the filtered colimit presentation of `Y` via `PreIndSpreads`, forms pushouts to
build a presentation of `Z`, and checks that each stage is in `P`. -/
lemma ind_comp_mem {P : MorphismProperty C} [P.IsStableUnderComposition]
    [P.IsStableUnderCobaseChange] [HasPushouts C] [PreIndSpreads.{w} P]
    {X Y Z : C} {f : X ⟶ Y} (hf : ind.{w} P f) {g : Y ⟶ Z} (hg : P g) :
    ind.{w} P (f ≫ g) := by
  obtain ⟨J, _, _, D, sX, tY, htY, hData⟩ := hf
  obtain ⟨j₀, T', g', q, hpush, hg'⟩ := P.exists_isPushout_of_isFiltered htY g hg
  let D' : CategoryTheory.Under j₀ ⥤ C :=
    (CategoryTheory.Under.post D ⋙ CategoryTheory.Under.pushout g') ⋙
      CategoryTheory.Under.forget _
  let c'₀ : Cocone D' :=
    (CategoryTheory.Under.pushout g' ⋙ CategoryTheory.Under.forget _).mapCocone
      ((Cocone.mk _ tY).underPost j₀)
  let c' : Cocone D' := c'₀.extend hpush.isoPushout.inv
  let hc' : IsColimit c' :=
    IsColimit.extendIso _ (isColimitOfPreserves _ (htY.underPost j₀))
  let s' : (Functor.const (CategoryTheory.Under j₀)).obj X ⟶ D' :=
    { app k := sX.app k.right ≫ pushout.inl (D.map k.hom) g'
      naturality k l a := by
        have hnat := sX.naturality a.right
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at hnat
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        dsimp [D', CategoryTheory.Under.post, CategoryTheory.Under.pushout]
        rw [Category.assoc, pushout.inl_desc, ← Category.assoc, ← hnat] }
  refine ⟨CategoryTheory.Under j₀, inferInstance, inferInstance,
      D', s', c'.ι, hc', fun k ↦ ⟨?_, ?_⟩⟩
  · exact P.comp_mem _ _ (hData k.right).1 (P.pushout_inl _ _ hg')
  · have hkey : pushout.inl (D.map k.hom) g' ≫ c'₀.ι.app k =
        tY.app k.right ≫ pushout.inl ((Cocone.mk _ tY).ι.app j₀) g' := by
      dsimp [c'₀]
      exact pushout.inl_desc _ _ _
    have hcomp : pushout.inl (D.map k.hom) g' ≫ c'.ι.app k = tY.app k.right ≫ g := by
      simp only [c', Cocone.extend_ι, NatTrans.comp_app, Functor.const_map_app]
      rw [← Category.assoc, hkey, Category.assoc, hpush.inl_isoPushout_inv]
    dsimp only [s']
    rw [Category.assoc, hcomp, ← Category.assoc, (hData k.right).2]

/-- If `P` ind-spreads, then `ind P` is stable under composition, provided the assumptions of
`MorphismProperty.ind_ind` are satisfied: `LocallySmall.{w} C` and
`P ≤ isFinitelyPresentable.{w} C`. -/
lemma IsStableUnderComposition.ind_of_le_isFinitelyPresentable {P : MorphismProperty C}
    [P.IsStableUnderComposition] [P.IsStableUnderCobaseChange] [HasPushouts C]
    [PreIndSpreads.{w} P] [LocallySmall.{w} C] (H : P ≤ isFinitelyPresentable.{w} C) :
    (ind.{w} P).IsStableUnderComposition where
  comp_mem f g hf hg := by
    rw [← ind_ind H]
    obtain ⟨J, _, _, D, sY, tZ, htZ, hData⟩ := hg
    refine ⟨J, ‹_›, ‹_›, D, (Functor.const J).map f ≫ sY, tZ, htZ, fun k ↦ ⟨?_, ?_⟩⟩
    · simpa using ind_comp_mem hf (hData k).1
    · simpa using f ≫= (hData k).2

/--
A property of morphisms `P` is said to pro-spread if `P`-morphisms into cofiltered limits
descend to a finite level. More precisely, let `Dᵢ` be a cofiltered family of objects.
Then:

- if `f : T ⟶ lim Dᵢ` satisfies `P`, there exists an index `j` and a pullback square
  ```
    T ----f---> lim Dᵢ
    |             |
    |             |
    v             v
    T' ----f'---> Dⱼ
  ```
  such that `f'` satisfies `P`.
-/
class PreProSpreads (P : MorphismProperty C) : Prop where
  exists_isPullback {J : Type w} [SmallCategory J] [IsCofiltered J] {D : J ⥤ C}
    (c : Cone D) (_ : IsLimit c) {T : C} (f : T ⟶ c.pt) :
    P f →
    ∃ (j : J) (T' : C) (f' : T' ⟶ D.obj j) (g : T ⟶ T'),
      IsPullback f g (c.π.app j) f' ∧ P f'

alias exists_isPullback_of_isCofiltered := PreProSpreads.exists_isPullback

lemma PreProSpreads.op_iff (P : MorphismProperty C) :
    PreProSpreads.{w} P.op ↔ PreIndSpreads.{w} P := by
  refine ⟨fun h ↦ ⟨fun {J} _ _ D c hc T f hf ↦ ?_⟩, fun h ↦ ⟨fun {J} _ _ D c hc T f hf ↦ ?_⟩⟩
  · obtain ⟨j, T', f', g, h, hf'⟩ := P.op.exists_isPullback_of_isCofiltered c.op hc.op f.op hf
    exact ⟨j.unop, T'.unop, f'.unop, g.unop, h.unop.flip, hf'⟩
  · obtain ⟨j, T', f', g, h, hf'⟩ := P.exists_isPushout_of_isFiltered
      (isColimitCoconeLeftOpOfCone _ hc) f.unop hf
    exact ⟨j.unop, Opposite.op T', f'.op, g.op, h.op.flip, hf'⟩

instance PreProSpreads.op [PreIndSpreads.{w} P] : PreProSpreads.{w} P.op := by
  rwa [PreProSpreads.op_iff]

lemma PreIndSpreads.op_iff (P : MorphismProperty C) :
    PreIndSpreads.{w} P.op ↔ PreProSpreads.{w} P := by
  refine ⟨fun h ↦ ⟨fun {J} _ _ D c hc T f hf ↦ ?_⟩, fun h ↦ ⟨fun {J} _ _ D c hc T f hf ↦ ?_⟩⟩
  · obtain ⟨j, T', f', g, h, hf'⟩ := P.op.exists_isPushout_of_isFiltered hc.op f.op hf
    exact ⟨j.unop, T'.unop, f'.unop, g.unop, h.unop.flip, hf'⟩
  · obtain ⟨j, T', f', g, h, hf'⟩ := P.exists_isPullback_of_isCofiltered
      (coneLeftOpOfCocone c) (isLimitConeLeftOpOfCocone _ hc) f.unop hf
    exact ⟨j.unop, Opposite.op T', f'.op, g.op, h.op.flip, hf'⟩

instance PreIndSpreads.op [PreProSpreads.{w} P] : PreIndSpreads.{w} P.op := by
  rwa [PreIndSpreads.op_iff]

/--
- Given a `lim Dᵢ`-morphism `f : A = lim Dᵢ ×_[Dᵢ] A' ⟶ lim Dᵢ ×_[Dⱼ] B' = B` where `Dᵢ ⟶ A'` and
  `Dⱼ ⟶ B'` satisfiy `P`, there exists
  `k ≥ i` and `k ≥ j` and a diagram
  ```
  A ---------------> Dₖ ×_[Dᵢ] A'
  |                      |
  f                      f'
  |                      |
  v                      v
  B ---------------> Dₖ ×_[Dⱼ] B'
  ```.
-/
class ProSpreads (P : MorphismProperty C) : Prop extends PreProSpreads.{w} P where
  exists_isPullback_of_hom {J : Type w} [SmallCategory J] [IsCofiltered J] {D : J ⥤ C}
    (c : Cone D) (_ : IsLimit c)
    {A B A' B' : C} (f : A ⟶ B) (pA : A ⟶ c.pt) (pB : B ⟶ c.pt) (_hf : f ≫ pB = pA)
    {jA jB : J}
    (qA : A ⟶ A') (qB : B ⟶ B') (gA : A' ⟶ D.obj jA) (gB : B' ⟶ D.obj jB)
    (hA : IsPullback pA qA (c.π.app jA) gA)
    (hB : IsPullback pB qB (c.π.app jB) gB) :
    P gA → P gB →
    ∃ (j : J) (tA : j ⟶ jA) (tB : j ⟶ jB) (PA PB : C)
      (PA₁ : PA ⟶ D.obj j) (PA₂ : PA ⟶ A') (PB₁ : PB ⟶ D.obj j) (PB₂ : PB ⟶ B')
      (hPA : IsPullback PA₁ PA₂ (D.map tA) gA) (hPB : IsPullback PB₁ PB₂ (D.map tB) gB)
      (f' : PA ⟶ PB),
      f' ≫ PB₁ = PA₁ ∧
      f ≫ hPB.lift (pB ≫ c.π.app j) qB (by simp [hB.w]) =
        hPA.lift (pA ≫ c.π.app j) qA (by simp [hA.w]) ≫ f'

alias exists_isPullback_of_isCofiltered_of_hom := ProSpreads.exists_isPullback_of_hom

/-- If `P` pro-spreads, then `pro P` is stable under composition, provided the assumptions of
`MorphismProperty.ind_ind` are satisfied in `Cᵒᵖ`: `LocallySmall.{w} C` and
`P.op ≤ isFinitelyPresentable.{w} Cᵒᵖ`. This is the dual of
`MorphismProperty.IsStableUnderComposition.ind_of_le_isFinitelyPresentable`. -/
lemma IsStableUnderComposition.pro_of_le_isFinitelyPresentable {P : MorphismProperty C}
    [P.IsStableUnderComposition] [P.IsStableUnderBaseChange] [HasPullbacks C]
    [PreProSpreads.{w} P] [LocallySmall.{w} C] (H : P.op ≤ isFinitelyPresentable.{w} Cᵒᵖ) :
    IsStableUnderComposition (pro.{w} P) := by
  have : (ind.{w} P.op).IsStableUnderComposition :=
    .ind_of_le_isFinitelyPresentable H
  refine ⟨fun {X Y Z} f g hf hg ↦ ?_⟩
  rw [pro_eq_unop_ind_op] at hf hg ⊢
  exact (ind.{w} P.op).comp_mem g.op f.op hg hf

/-- If `P` pro-spreads, then `pro P` is multiplicative, provided the assumptions of
`MorphismProperty.ind_ind` are satisfied in `Cᵒᵖ`: `LocallySmall.{w} C` and
`P.op ≤ isFinitelyPresentable.{w} Cᵒᵖ`. -/
lemma IsMultiplicative.pro_of_le_isFinitelyPresentable {P : MorphismProperty C}
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] [HasPullbacks C]
    [PreProSpreads.{w} P] [LocallySmall.{w} C] (H : P.op ≤ isFinitelyPresentable.{w} Cᵒᵖ) :
    (pro.{w} P).IsMultiplicative := by
  have := IsStableUnderComposition.pro_of_le_isFinitelyPresentable H
  constructor

/-- If `P`-morphisms are finitely presentable and `P` cancels from the left, then `ind P`
cancels `P`-morphisms from the left: if `f` satisfies `P` and `f ≫ g` satisfies `ind P`,
then `g` satisfies `ind P`. -/
lemma ind_hasOfPrecompProperty {P : MorphismProperty C} [P.HasOfPrecompProperty P]
    (hP : P ≤ isFinitelyPresentable.{w} C) :
    (ind.{w} P).HasOfPrecompProperty P where
  of_precomp {X Y Z} f g hf hfg := by
    obtain ⟨J, _, _, D, t, s, hs, hts⟩ := hfg
    obtain ⟨j₀, q, hq1, hq2⟩ := exists_hom_of_isFinitelyPresentable hs (hP _ hf) t g
      fun j ↦ (hts j).2
    refine ⟨CategoryTheory.Under j₀, inferInstance, inferInstance,
      CategoryTheory.Under.post D ⋙ CategoryTheory.Under.forget _,
      { app k := q ≫ D.map k.hom
        naturality {k l} a := by
          dsimp
          rw [Category.id_comp, Category.assoc, ← Functor.map_comp, CategoryTheory.Under.w a] },
      ((CategoryTheory.Under.forget _).mapCocone ((Cocone.mk _ s).underPost j₀)).ι,
      isColimitOfPreserves (CategoryTheory.Under.forget _) (hs.underPost j₀),
      fun k ↦ ⟨?_, ?_⟩⟩
    · have ht : f ≫ q ≫ D.map k.hom = t.app k.right := by
        rw [← Category.assoc, hq1]
        simpa using (t.naturality k.hom).symm
      exact MorphismProperty.of_precomp (W := P) (W' := P) f _ hf
        (by rw [ht]; exact (hts k.right).1)
    · change (q ≫ D.map k.hom) ≫ s.app k.right = g
      rw [Category.assoc, show D.map k.hom ≫ s.app k.right = s.app j₀ from by simp]
      exact hq2

/-- Cancellation for ind-`P`-morphisms: if `f` and `f ≫ g` satisfy `ind P`, then so does `g`,
provided `P`-morphisms are finitely presentable, `P` is stable under cobase change and `P`
cancels from the left. -/
lemma ind_hasOfPrecompProperty_ind {P : MorphismProperty C} [HasPushouts C]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [LocallySmall.{w} C]
    (hP : P ≤ isFinitelyPresentable.{w} C) :
    (ind.{w} P).HasOfPrecompProperty (ind.{w} P) where
  of_precomp {X Y Z} f g hf hfg := by
    have : (ind.{w} P).HasOfPrecompProperty P := ind_hasOfPrecompProperty hP
    rw [← ind_ind hP]
    obtain ⟨I, _, _, B, t, c, hc, htc⟩ := hf
    have hind (i : I) : ind.{w} P (c.app i ≫ g) := by
      refine MorphismProperty.of_precomp (W := ind.{w} P) (W' := P) (t.app i) _ (htc i).1 ?_
      rw [← Category.assoc, (htc i).2]
      exact hfg
    let E : I ⥤ C :=
      { obj i := pushout (c.app i) (c.app i ≫ g)
        map {i i'} a := pushout.desc (pushout.inl _ _) (pushout.inr _ _) (by
          have hnat : c.app i = B.map a ≫ c.app i' := by simp
          rw [hnat]
          simp only [Category.assoc, pushout.condition])
        map_id i := by apply pushout.hom_ext <;> simp
        map_comp {i i' i''} a b := by apply pushout.hom_ext <;> simp }
    have hinr {i i' : I} (a : i ⟶ i') :
        pushout.inr (c.app i) (c.app i ≫ g) ≫ E.map a =
          pushout.inr (c.app i') (c.app i' ≫ g) := by
      simp [E]
    have hinl {i i' : I} (a : i ⟶ i') :
        pushout.inl (c.app i) (c.app i ≫ g) ≫ E.map a =
          pushout.inl (c.app i') (c.app i' ≫ g) := by
      simp [E]
    have hinrw : ∀ (w : Cocone E) (i i' : I),
        pushout.inr (c.app i) (c.app i ≫ g) ≫ w.ι.app i =
          pushout.inr (c.app i') (c.app i' ≫ g) ≫ w.ι.app i' := by
      have h1 : ∀ (w : Cocone E) {i i' : I} (a : i ⟶ i'),
          pushout.inr (c.app i) (c.app i ≫ g) ≫ w.ι.app i =
            pushout.inr (c.app i') (c.app i' ≫ g) ≫ w.ι.app i' := fun w i i' a ↦ by
        rw [← w.w a, ← Category.assoc, hinr a]
      intro w i i'
      exact (h1 w (IsFiltered.leftToMax i i')).trans (h1 w (IsFiltered.rightToMax i i')).symm
    have hinlw : ∀ (w : Cocone E) {i i' : I} (a : i ⟶ i'),
        pushout.inl (c.app i) (c.app i ≫ g) ≫ w.ι.app i =
          pushout.inl (c.app i') (c.app i' ≫ g) ≫ w.ι.app i' := fun w i i' a ↦ by
      rw [← w.w a, ← Category.assoc, hinl a]
    obtain ⟨i₀⟩ : Nonempty I := IsFiltered.nonempty
    refine ⟨I, ‹_›, ‹_›, E,
      { app i := pushout.inl _ _
        naturality {i i'} a := by
          dsimp
          rw [Category.id_comp, hinl a] },
      { app i := pushout.desc (f := c.app i) (g := c.app i ≫ g) g (𝟙 Z) (by simp)
        naturality {i i'} a := by
          apply pushout.hom_ext <;> simp [E] },
      ?_, fun i ↦ ⟨(ind.{w} P).pushout_inl _ _ (hind i), by simp⟩⟩
    refine
      { desc := fun w ↦ pushout.inr (c.app i₀) (c.app i₀ ≫ g) ≫ w.ι.app i₀
        fac := fun w i ↦ ?_
        uniq := fun w m hm ↦ ?_ }
    · dsimp only
      rw [hinrw w i₀ i]
      apply pushout.hom_ext
      · rw [pushout.inl_desc_assoc]
        refine hc.hom_ext fun j ↦ ?_
        have hwk := hinrw w i (IsFiltered.max i j)
        have hil := hinlw w (IsFiltered.leftToMax i j)
        have hcb : B.map (IsFiltered.rightToMax i j) ≫ c.app (IsFiltered.max i j) =
            c.app j := by simp
        dsimp only
        rw [hwk, hil, ← hcb]
        simp only [Category.assoc, pushout.condition_assoc]
      · rw [pushout.inr_desc_assoc, Category.id_comp]
    · rw [← hm i₀]
      dsimp only
      rw [← Category.assoc, pushout.inr_desc, Category.id_comp]

end MorphismProperty

end CategoryTheory
