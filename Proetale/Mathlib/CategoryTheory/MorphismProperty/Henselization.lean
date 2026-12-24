/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Proetale.Mathlib.CategoryTheory.MorphismProperty.IndSpreads

/-!
# Generalized Henselization as a Left Kan Extension and Orthogonal Factorization System

Given an arbitrary category `C` with pushouts and small filtered colimits, and a morphism property
`P : MorphismProperty C` satisfying `MorphismProperty.HasHenselization.{w} P`:
- `P` contains identities and is closed under composition (`P.IsMultiplicative`),
- `P` respects isomorphisms (`P.RespectsIso`),
- `P` is stable under cobase change (`P.IsStableUnderCobaseChange`),
- `P` is closed under codiagonals `pushout.desc (𝟙 Y) (𝟙 Y) rfl : Y ⨿_X Y ⟶ Y`,
- `P` pre-ind-spreads (`MorphismProperty.PreIndSpreads.{w} P`),
- `P.Under ⊤ X` is essentially `w`-small for every `X : C`,

we show that the entire generalized Henselization formalism makes sense in `C` and is a special
case of **pointwise left Kan extensions (density comonads)** and **orthogonal factorization
systems**:

1. **Right orthogonality (`P.rlp`)**: Because codiagonals of `P`-morphisms lie in `P`,
   `f : X ⟶ Y` belongs to `P.rlp` if and only if every `P`-morphism `u : X ⟶ Z` over `Y`
   admits a retraction (`rlp_iff_exists_retraction`), and all lifts against `P` and `ind.{w} P`
   are **unique** (`existsUnique_lift_of_rlp`, `existsUnique_lift_of_ind_of_rlp`).
2. **Pointwise Left Kan Extension / Density Comonad**: For every `X : C`, the inclusion
   `ι_X := P.Under.forget ⊤ X : P.Under ⊤ X ⥤ Under X` has a pointwise left Kan extension
   `henselizationFunctor.{w} P X := ι_X.leftKanExtension ι_X : Under X ⥤ Under X`
   (the **density comonad** of `ι_X`). For each `f : X ⟶ Y`, the comma category
   `CostructuredArrow ι_X (Under.mk f)` is filtered and essentially `w`-small, so the value
   `H_P(f) := ((henselizationFunctor.{w} P X).obj (Under.mk f)).right` is computed as the filtered
   colimit `colim_{(B, B →_X Y), X → B ∈ P} B`.
3. **Orthogonal Factorization System**: The counit `ε : Lan_{ι_X}(ι_X) ⟶ 𝟭 (Under X)` at
   `Under.mk f` gives a factorization `f = λ_f ≫ ρ_f` with `ind.{w} P λ_f` and `P.rlp ρ_f`.
   Because lifts are unique, `P.rlp.llp = ind.{w} P` (automatically without assuming retract
   stability), so `(ind.{w} P, P.rlp)` is a weak factorization system
   (`isWeakFactorizationSystem_ind_rlp`) with unique lifts — an **orthogonal factorization
   system**.
4. **Universal properties**:
   - In `Over Y`: `(H_P(f), ρ_f)` is initial among factorizations of `f` through a `P.rlp`
     morphism (`existsUnique_lift_over`), i.e., a reflector onto `P.rlp.Over ⊤ Y`.
   - In `Under X`: `(H_P(f), λ_f)` is terminal among factorizations of `f` through an `ind.{w} P`
     morphism (`existsUnique_lift_under`), i.e., `henselizationFunctor.{w} P X` is an idempotent
     comonad (coreflector onto `(ind.{w} P).Under ⊤ X`).
   - `P.rlp f ↔ IsIso λ_f` and `ind.{w} P f ↔ IsIso ρ_f`.

## References
- Cassidy–Hébert–Kelly (1985), *Reflective subcategories, localizations and factorization systems*
- Freyd–Kelly (1972), *Categories of continuous functors, I*
- Stacks Project, Tag 09XE / 09XI (Henselian pairs), Tag 097V (w-local / ind-étale covers)
-/

universe w v u

namespace CategoryTheory

open Category Limits

namespace MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Hypotheses on a morphism property `P` in an arbitrary category `C` guaranteeing that
`(ind.{w} P, P.rlp)` is an orthogonal factorization system on `C`, with factorization computed by
the pointwise left Kan extension (density comonad) of `P.Under ⊤ X ⥤ Under X`. -/
class HasHenselization (P : MorphismProperty C) [HasPushouts C] : Prop extends
    P.IsMultiplicative, P.IsStableUnderCobaseChange, PreIndSpreads.{w} P where
  respectsIso : P.RespectsIso := by infer_instance
  codiag_mem : ∀ {X Y : C} (f : X ⟶ Y),
    P f → P (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y)
  essentiallySmall_under : ∀ (X : C), EssentiallySmall.{w} (P.Under ⊤ X)

attribute [instance] HasHenselization.respectsIso HasHenselization.essentiallySmall_under

section OrthogonalLifting

variable {P : MorphismProperty C} [HasPushouts C] [HasHenselization.{w} P]

/-- A morphism `f : X ⟶ Y` has the right lifting property against `P` if and only if every
`P`-morphism `u : X ⟶ Z` equipped with `v : Z ⟶ Y` satisfying `u ≫ v = f` admits a retraction
`s : Z ⟶ X` with `u ≫ s = 𝟙 X` and `s ≫ f = v`. -/
lemma rlp_iff_exists_retraction {X Y : C} {f : X ⟶ Y} :
    P.rlp f ↔ ∀ {Z : C} (u : X ⟶ Z), P u → ∀ (v : Z ⟶ Y), u ≫ v = f →
      ∃ s : Z ⟶ X, u ≫ s = 𝟙 X ∧ s ≫ f = v := by
  constructor
  · intro hf Z u hu v hv
    haveI : HasLiftingProperty u f := hf u hu
    have hsq : CommSq (𝟙 X) u f v := ⟨by simp [hv]⟩
    exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
  · intro hf A B u hu
    refine ⟨fun {φ} {v} sq ↦ ?_⟩
    have hQ : P (pushout.inr u φ) := P.pushout_inr u φ hu
    let vQ : pushout u φ ⟶ Y := pushout.desc v f sq.w.symm
    have hvQ : pushout.inr u φ ≫ vQ = f := pushout.inr_desc v f sq.w.symm
    obtain ⟨s, hs1, hs2⟩ := hf (pushout.inr u φ) hQ vQ hvQ
    exact CommSq.HasLift.mk'
      { l := pushout.inl u φ ≫ s
        fac_left := by rw [← Category.assoc, pushout.condition, Category.assoc, hs1, comp_id]
        fac_right := by rw [Category.assoc, hs2, pushout.inl_desc] }

/-- **Uniqueness of lifts against `P`**: if `P.rlp f` and `P u`, then any two lifts of the same
commutative square are equal. This uses closure of `P` under codiagonals and cobase change. -/
lemma eq_of_comp_eq_of_rlp {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
    {u : A ⟶ B} (hu : P u) {g₁ g₂ : B ⟶ X}
    (hA : u ≫ g₁ = u ≫ g₂) (hY : g₁ ≫ f = g₂ ≫ f) :
    g₁ = g₂ := by
  let codiag : pushout u u ⟶ B := pushout.desc (𝟙 B) (𝟙 B) rfl
  have hcod : P codiag := HasHenselization.codiag_mem u hu
  let pair : pushout u u ⟶ X := pushout.desc g₁ g₂ hA
  have hpair_sq : codiag ≫ (g₁ ≫ f) = pair ≫ f := by
    apply pushout.hom_ext
    · simp [codiag, pair]
    · simp [codiag, pair, hY]
  have hQ : P (pushout.inr codiag pair) := P.pushout_inr codiag pair hcod
  let vQ : pushout codiag pair ⟶ Y := pushout.desc (g₁ ≫ f) f hpair_sq
  have hvQ : pushout.inr codiag pair ≫ vQ = f := pushout.inr_desc _ _ _
  obtain ⟨s, hs1, -⟩ := (rlp_iff_exists_retraction.mp hf) (pushout.inr codiag pair) hQ vQ hvQ
  have h1 : g₁ = pushout.inl codiag pair ≫ s := by
    calc g₁ = pushout.inl u u ≫ pair := by simp [pair]
      _ = pushout.inl u u ≫ pair ≫ (pushout.inr codiag pair ≫ s) := by rw [hs1, comp_id]
      _ = (pushout.inl u u ≫ (pair ≫ pushout.inr codiag pair)) ≫ s := by simp [Category.assoc]
      _ = (pushout.inl u u ≫ (codiag ≫ pushout.inl codiag pair)) ≫ s := by
            rw [← pushout.condition]
      _ = (pushout.inl u u ≫ codiag) ≫ pushout.inl codiag pair ≫ s := by simp [Category.assoc]
      _ = pushout.inl codiag pair ≫ s := by simp [codiag]
  have h2 : g₂ = pushout.inl codiag pair ≫ s := by
    calc g₂ = pushout.inr u u ≫ pair := by simp [pair]
      _ = pushout.inr u u ≫ pair ≫ (pushout.inr codiag pair ≫ s) := by rw [hs1, comp_id]
      _ = (pushout.inr u u ≫ (pair ≫ pushout.inr codiag pair)) ≫ s := by simp [Category.assoc]
      _ = (pushout.inr u u ≫ (codiag ≫ pushout.inl codiag pair)) ≫ s := by
            rw [← pushout.condition]
      _ = (pushout.inr u u ≫ codiag) ≫ pushout.inl codiag pair ≫ s := by simp [Category.assoc]
      _ = pushout.inl codiag pair ≫ s := by simp [codiag]
  exact h1.trans h2.symm

/-- **Unique right lifting property against `P`**. -/
lemma existsUnique_lift_of_rlp {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
    {u : A ⟶ B} (hu : P u) {φ : A ⟶ X} {v : B ⟶ Y} (hsq : u ≫ v = φ ≫ f) :
    ∃! g : B ⟶ X, u ≫ g = φ ∧ g ≫ f = v := by
  haveI : HasLiftingProperty u f := hf u hu
  have sq : CommSq φ u f v := ⟨hsq.symm⟩
  refine ⟨sq.lift, ⟨sq.fac_left, sq.fac_right⟩, fun g' ⟨hg'1, hg'2⟩ ↦ ?_⟩
  exact eq_of_comp_eq_of_rlp hf hu (hg'1.trans sq.fac_left.symm) (hg'2.trans sq.fac_right.symm)

/-- **Uniqueness of lifts against `ind.{w} P`**. -/
lemma eq_of_comp_ind_eq_of_rlp {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
    {u : A ⟶ B} (hu : ind.{w} P u) {g₁ g₂ : B ⟶ X}
    (hA : u ≫ g₁ = u ≫ g₂) (hY : g₁ ≫ f = g₂ ≫ f) :
    g₁ = g₂ := by
  obtain ⟨J, _, _, D, t, s, hs_colim, hts⟩ := hu
  refine hs_colim.hom_ext fun j ↦ ?_
  refine eq_of_comp_eq_of_rlp hf (hts j).1 ?_ ?_
  · rw [← Category.assoc, ← Category.assoc, (hts j).2, hA]
  · rw [Category.assoc, Category.assoc, hY]

/-- **Unique right lifting property against `ind.{w} P`**. -/
lemma existsUnique_lift_of_ind_of_rlp {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
    {u : A ⟶ B} (hu : ind.{w} P u) {φ : A ⟶ X} {v : B ⟶ Y} (hsq : u ≫ v = φ ≫ f) :
    ∃! g : B ⟶ X, u ≫ g = φ ∧ g ≫ f = v := by
  have hu' : ind.{w} P u := hu
  obtain ⟨J, _, _, D, t, s, hs_colim, hts⟩ := hu
  have hstep : ∀ j : J, ∃! gj : D.obj j ⟶ X,
      t.app j ≫ gj = φ ∧ gj ≫ f = s.app j ≫ v := fun j ↦
    existsUnique_lift_of_rlp hf (hts j).1 (by rw [← Category.assoc, (hts j).2, hsq])
  let gCocone : Cocone D :=
    { pt := X
      ι :=
        { app := fun j ↦ (hstep j).choose
          naturality := fun j₁ j₂ α ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, comp_id]
            refine (hstep j₁).choose_spec.2 (D.map α ≫ (hstep j₂).choose) ⟨?_, ?_⟩
            · have ht_nat := t.naturality α
              simp only [Functor.const_obj_map] at ht_nat
              rw [← Category.assoc, ← ht_nat]
              simpa using (hstep j₂).choose_spec.1.1
            · have hs_nat := s.naturality α
              simp only [Functor.const_obj_map] at hs_nat
              rw [Category.assoc, (hstep j₂).choose_spec.1.2, ← Category.assoc, hs_nat]
              simp } }
  let g : B ⟶ X := hs_colim.desc gCocone
  have hg1 : u ≫ g = φ := by
    obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
    rw [← (hts j₀).2, Category.assoc, hs_colim.fac gCocone j₀]
    exact (hstep j₀).choose_spec.1.1
  have hg2 : g ≫ f = v := by
    refine hs_colim.hom_ext fun j ↦ ?_
    rw [← Category.assoc, hs_colim.fac gCocone j]
    exact (hstep j).choose_spec.1.2
  refine ⟨g, ⟨hg1, hg2⟩, fun g' ⟨hg'1, hg'2⟩ ↦ ?_⟩
  exact eq_of_comp_ind_eq_of_rlp hf hu' (hg'1.trans hg1.symm) (hg'2.trans hg2.symm)

lemma ind_le_rlp_llp : ind.{w} P ≤ P.rlp.llp := by
  intro A B u hu X Y f hf
  refine ⟨fun {φ} {v} sq ↦ ?_⟩
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := existsUnique_lift_of_ind_of_rlp hf hu sq.w.symm
  exact CommSq.HasLift.mk' { l := g, fac_left := hg1, fac_right := hg2 }

@[simp]
lemma rlp_ind_eq : (ind.{w} P).rlp = P.rlp := by
  refine le_antisymm ?_ ?_
  · intro X Y f hf A B u hu
    exact hf u (le_ind.{w} P u hu)
  · rw [← le_llp_iff_le_rlp]
    exact ind_le_rlp_llp

end OrthogonalLifting

section KanExtension

variable (P : MorphismProperty C) [HasPushouts C] [HasHenselization.{w} P]

/-- For a fixed source `X : C`, the category of `P`-morphisms out of `X` equipped with a
factorization of `f : X ⟶ Y` is the costructured arrow category
`CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) (Under.mk f)`.
We show it is filtered. -/
instance isFiltered_costructuredArrow_under {X : C} (Y : CategoryTheory.Under X) :
    IsFiltered (CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y) where
  nonempty :=
    ⟨CategoryTheory.CostructuredArrow.mk
      (Y := MorphismProperty.Under.mk (P := P) (Q := ⊤) (𝟙 X) (P.id_mem X))
      (CategoryTheory.Under.homMk Y.hom (id_comp _))⟩
  cocone_objs A B := by
    let Q : C := pushout A.left.hom B.left.hom
    have hQ : P (A.left.hom ≫ pushout.inl A.left.hom B.left.hom) :=
      P.comp_mem _ _ A.left.prop (P.pushout_inl _ _ B.left.prop)
    let QObj : P.Under ⊤ X :=
      MorphismProperty.Under.mk (P := P) (Q := ⊤)
        (A.left.hom ≫ pushout.inl A.left.hom B.left.hom) hQ
    let vQ : (MorphismProperty.Under.forget P ⊤ X).obj QObj ⟶ Y :=
      CategoryTheory.Under.homMk
        (pushout.desc A.hom.right B.hom.right (A.hom.w.trans B.hom.w.symm))
        (by dsimp [QObj]; rw [Category.assoc, pushout.inl_desc]; exact A.hom.w)
    let Z : CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y :=
      CategoryTheory.CostructuredArrow.mk vQ
    let iA : A ⟶ Z := CategoryTheory.CostructuredArrow.homMk
      (MorphismProperty.Under.homMk (pushout.inl A.left.hom B.left.hom) rfl trivial)
      (by ext; exact pushout.inl_desc _ _ _)
    let iB : B ⟶ Z := CategoryTheory.CostructuredArrow.homMk
      (MorphismProperty.Under.homMk (pushout.inr A.left.hom B.left.hom)
        pushout.condition.symm trivial)
      (by ext; exact pushout.inr_desc _ _ _)
    exact ⟨Z, iA, iB, trivial⟩
  cocone_maps A B α β := by
    let uA : X ⟶ A.left.right := A.left.hom
    let codiag : pushout uA uA ⟶ A.left.right := pushout.desc (𝟙 _) (𝟙 _) rfl
    have hcod : P codiag := HasHenselization.codiag_mem uA A.left.prop
    have hαw : uA ≫ α.left.right = B.left.hom := by simp [uA]
    have hβw : uA ≫ β.left.right = B.left.hom := by simp [uA]
    let pair : pushout uA uA ⟶ B.left.right :=
      pushout.desc α.left.right β.left.right (hαw.trans hβw.symm)
    let Q : C := pushout codiag pair
    have hQ : P (B.left.hom ≫ pushout.inr codiag pair) :=
      P.comp_mem _ _ B.left.prop (P.pushout_inr codiag pair hcod)
    have hαv : α.left.right ≫ B.hom.right = A.hom.right :=
      congrArg CommaMorphism.right (CategoryTheory.CostructuredArrow.w α)
    have hβv : β.left.right ≫ B.hom.right = A.hom.right :=
      congrArg CommaMorphism.right (CategoryTheory.CostructuredArrow.w β)
    have hsq : codiag ≫ A.hom.right = pair ≫ B.hom.right := by
      apply pushout.hom_ext
      · simp [codiag, pair, hαv]
      · simp [codiag, pair, hβv]
    let QObj : P.Under ⊤ X :=
      MorphismProperty.Under.mk (P := P) (Q := ⊤) (B.left.hom ≫ pushout.inr codiag pair) hQ
    let vQ : (MorphismProperty.Under.forget P ⊤ X).obj QObj ⟶ Y :=
      CategoryTheory.Under.homMk (pushout.desc A.hom.right B.hom.right hsq)
        (by dsimp [QObj]; rw [Category.assoc, pushout.inr_desc]; exact B.hom.w)
    let Z : CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y :=
      CategoryTheory.CostructuredArrow.mk vQ
    let γ : B ⟶ Z := CategoryTheory.CostructuredArrow.homMk
      (MorphismProperty.Under.homMk (pushout.inr codiag pair) rfl trivial)
      (by ext; exact pushout.inr_desc _ _ _)
    refine ⟨Z, γ, ?_⟩
    apply CategoryTheory.CostructuredArrow.hom_ext
    apply MorphismProperty.Under.Hom.ext
    change α.left.right ≫ pushout.inr codiag pair = β.left.right ≫ pushout.inr codiag pair
    calc α.left.right ≫ pushout.inr codiag pair
        = (pushout.inl uA uA ≫ pair) ≫ pushout.inr codiag pair := by simp [pair]
      _ = pushout.inl uA uA ≫ (codiag ≫ pushout.inl codiag pair) := by
            rw [Category.assoc, ← pushout.condition]
      _ = pushout.inl codiag pair := by rw [← Category.assoc]; simp [codiag]
      _ = (pushout.inr uA uA ≫ codiag) ≫ pushout.inl codiag pair := by simp [codiag]
      _ = pushout.inr uA uA ≫ (pair ≫ pushout.inr codiag pair) := by
            rw [Category.assoc, pushout.condition]
      _ = β.left.right ≫ pushout.inr codiag pair := by rw [← Category.assoc]; simp [pair]

/-- The comma category `CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y` is essentially
`w`-small whenever `P.Under ⊤ X` is essentially `w`-small and `C` is locally `w`-small. -/
instance essentiallySmall_costructuredArrow_under [LocallySmall.{w} C]
    {X : C} (Y : CategoryTheory.Under X) :
    EssentiallySmall.{w}
      (CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y) := by
  obtain ⟨D, _, ⟨e⟩⟩ := EssentiallySmall.equiv_smallCategory (C := P.Under ⊤ X)
  let eq : CategoryTheory.CostructuredArrow (e.inverse ⋙ MorphismProperty.Under.forget P ⊤ X) Y ⥤
      CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y :=
    CategoryTheory.Comma.map (F₂ := 𝟭 _) (Functor.rightUnitor _).inv (𝟙 _)
  haveI : eq.IsEquivalence := CategoryTheory.Comma.isEquivalenceMap _ _
  let f : CategoryTheory.CostructuredArrow (e.inverse ⋙ MorphismProperty.Under.forget P ⊤ X) Y →
      Σ d : D, ((MorphismProperty.Under.forget P ⊤ X).obj (e.inverse.obj d) ⟶ Y) :=
    fun x ↦ ⟨x.left, x.hom⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x1, ⟨⟨⟩⟩, x3⟩ ⟨y1, ⟨⟨⟩⟩, y3⟩ h
    obtain rfl : x1 = y1 := congrArg Sigma.fst h
    congr
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  haveI : Small.{w}
      (CategoryTheory.CostructuredArrow (e.inverse ⋙ MorphismProperty.Under.forget P ⊤ X) Y) := by
    haveI (d : D) :
        Small.{w} (((MorphismProperty.Under.forget P ⊤ X).obj (e.inverse.obj d)) ⟶ Y) :=
      small_of_injective (CategoryTheory.Under.forget X).map_injective
    exact small_of_injective hf_inj
  haveI : LocallySmall.{w}
      (CategoryTheory.CostructuredArrow (e.inverse ⋙ MorphismProperty.Under.forget P ⊤ X) Y) :=
    ⟨fun A B ↦ small_of_injective (CategoryTheory.CostructuredArrow.proj _ _).map_injective⟩
  haveI : EssentiallySmall.{w}
      (CategoryTheory.CostructuredArrow (e.inverse ⋙ MorphismProperty.Under.forget P ⊤ X) Y) :=
    essentiallySmall_of_small_of_locallySmall _
  exact essentiallySmall_of_fully_faithful.{w} eq.asEquivalence.inverse

variable [LocallySmall.{w} C] [HasFilteredColimitsOfSize.{w, w} C]

/-- The inclusion `MorphismProperty.Under.forget P ⊤ X : P.Under ⊤ X ⥤ Under X` admits a
**pointwise left Kan extension** along itself (the **density comonad** of
`MorphismProperty.Under.forget P ⊤ X`). -/
instance hasPointwiseLeftKanExtension_underForget (X : C) :
    (MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X) := by
  intro Y
  dsimp [Functor.HasPointwiseLeftKanExtensionAt]
  let J := CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y
  let e : J ≌ SmallModel.{w} J := equivSmallModel.{w} J
  haveI : IsFiltered (SmallModel.{w} J) := IsFiltered.of_equivalence e
  haveI : HasColimitsOfShape (SmallModel.{w} J) (CategoryTheory.Under X) := inferInstance
  exact hasColimit_of_equivalence_comp e.symm

/-- The **generalized `P`-Henselization functor** on `Under X` is literally the pointwise left
Kan extension `Lan_{ι_X}(ι_X)` (the **density comonad** of `ι_X : P.Under ⊤ X ⥤ Under X`). -/
noncomputable def henselizationFunctor (X : C) :
    CategoryTheory.Under X ⥤ CategoryTheory.Under X :=
  (MorphismProperty.Under.forget P ⊤ X).leftKanExtension (MorphismProperty.Under.forget P ⊤ X)

instance isLeftKanExtension_henselizationFunctor (X : C) :
    (henselizationFunctor.{w} P X).IsLeftKanExtension
      ((MorphismProperty.Under.forget P ⊤ X).leftKanExtensionUnit
        (MorphismProperty.Under.forget P ⊤ X)) := by
  dsimp [henselizationFunctor]
  infer_instance

/-- The canonical counit `ε : Lan_{ι_X}(ι_X) ⟶ 𝟭 (Under X)` of the density comonad, induced by
the universal property of the left Kan extension applied to the identity extension
`(𝟭 (Under X), 𝟙 ι_X)`. -/
noncomputable def henselizationCounit (X : C) :
    henselizationFunctor.{w} P X ⟶ 𝟭 (CategoryTheory.Under X) :=
  Functor.descOfIsLeftKanExtension (henselizationFunctor.{w} P X)
    ((MorphismProperty.Under.forget P ⊤ X).leftKanExtensionUnit
      (MorphismProperty.Under.forget P ⊤ X))
    (𝟭 (CategoryTheory.Under X)) (𝟙 (MorphismProperty.Under.forget P ⊤ X))

/-- The generalized `P`-Henselization object `H_P(f)` of a morphism `f : X ⟶ Y` in `C`. -/
noncomputable def henselizationObj {X Y : C} (f : X ⟶ Y) : C :=
  ((henselizationFunctor.{w} P X).obj (CategoryTheory.Under.mk f)).right

/-- The left factor `λ_f : X ⟶ H_P(f)` of the Henselization factorization of `f : X ⟶ Y`. -/
noncomputable def henselizationLeft {X Y : C} (f : X ⟶ Y) : X ⟶ henselizationObj.{w} P f :=
  ((henselizationFunctor.{w} P X).obj (CategoryTheory.Under.mk f)).hom

/-- The right factor `ρ_f : H_P(f) ⟶ Y` of the Henselization factorization of `f : X ⟶ Y`. -/
noncomputable def henselizationRight {X Y : C} (f : X ⟶ Y) : henselizationObj.{w} P f ⟶ Y :=
  ((henselizationCounit.{w} P X).app (CategoryTheory.Under.mk f)).right

@[reassoc (attr := simp)]
lemma henselizationLeft_comp_right {X Y : C} (f : X ⟶ Y) :
    henselizationLeft.{w} P f ≫ henselizationRight.{w} P f = f :=
  ((henselizationCounit.{w} P X).app (CategoryTheory.Under.mk f)).w

/-- The left factor `λ_f : X ⟶ H_P(f)` belongs to `ind.{w} P`. -/
lemma ind_henselizationLeft {X Y : C} (f : X ⟶ Y) :
    ind.{w} P (henselizationLeft.{w} P f) := by
  let ι := MorphismProperty.Under.forget P ⊤ X
  let Y' := CategoryTheory.Under.mk f
  let J := CategoryTheory.CostructuredArrow ι Y'
  let e : J ≌ SmallModel.{w} J := equivSmallModel.{w} J
  haveI : IsFiltered (SmallModel.{w} J) := IsFiltered.of_equivalence e
  let D : SmallModel.{w} J ⥤ C :=
    e.inverse ⋙ CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι ⋙ CategoryTheory.Under.forget X
  let isoObj : (henselizationFunctor.{w} P X).obj Y' ≅
      colimit (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) :=
    ι.leftKanExtensionObjIsoColimit ι Y'
  let hcUnder : IsColimit
      ((colimit.cocone (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι)).whisker e.inverse) :=
    (Functor.Final.isColimitWhiskerEquiv e.inverse _).symm (colimit.isColimit _)
  let hcForget : IsColimit
      ((CategoryTheory.Under.forget X).mapCocone
        ((colimit.cocone (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι)).whisker e.inverse)) :=
    isColimitOfPreserves (CategoryTheory.Under.forget X) hcUnder
  let hc : IsColimit
      (((CategoryTheory.Under.forget X).mapCocone
        ((colimit.cocone (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι)).whisker
          e.inverse)).extend ((CategoryTheory.Under.forget X).mapIso isoObj.symm).hom) :=
    IsColimit.extendIso _ hcForget
  let t : (Functor.const (SmallModel.{w} J)).obj X ⟶ D :=
    { app := fun j ↦ (e.inverse.obj j).left.hom
      naturality := fun j₁ j₂ α ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, id_comp]
        change (e.inverse.obj j₂).left.hom =
          (e.inverse.obj j₁).left.hom ≫ (e.inverse.map α).left.right
        exact (by simp : (e.inverse.obj j₁).left.hom ≫ (e.inverse.map α).left.right =
          (e.inverse.obj j₂).left.hom).symm }
  refine ⟨SmallModel.{w} J, inferInstance, inferInstance, D, t, _, hc, fun j ↦ ⟨?_, ?_⟩⟩
  · exact (e.inverse.obj j).left.prop
  · dsimp only [t, Cocone.extend, Functor.mapCocone, Cocone.functoriality,
      Cocone.whisker, NatTrans.comp_app, Functor.const_map_app]
    have h1 : (e.inverse.obj j).left.hom ≫
        (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) (e.inverse.obj j)).right =
        (colimit (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι)).hom :=
      (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) (e.inverse.obj j)).w
    have h2 : (colimit (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι)).hom ≫ isoObj.inv.right =
        henselizationLeft.{w} P f := isoObj.inv.w
    rw [← Category.assoc]
    change ((e.inverse.obj j).left.hom ≫
      (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) (e.inverse.obj j)).right) ≫
      isoObj.inv.right = _
    rw [h1, h2]

/-- The right factor `ρ_f : H_P(f) ⟶ Y` belongs to `P.rlp` (is `P`-Henselian / right orthogonal
to `P`). -/
lemma rlp_henselizationRight {X Y : C} (f : X ⟶ Y) :
    P.rlp (henselizationRight.{w} P f) := by
  rw [rlp_iff_exists_retraction]
  intro Z u hu v hv
  let ι := MorphismProperty.Under.forget P ⊤ X
  let Y' := CategoryTheory.Under.mk f
  let J := CategoryTheory.CostructuredArrow ι Y'
  let e : J ≌ SmallModel.{w} J := equivSmallModel.{w} J
  haveI : IsFiltered (SmallModel.{w} J) := IsFiltered.of_equivalence e
  let isoObj : (henselizationFunctor.{w} P X).obj Y' ≅
      colimit (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) :=
    ι.leftKanExtensionObjIsoColimit ι Y'
  let cBase : Cocone (e.inverse ⋙ CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι ⋙
      CategoryTheory.Under.forget X) :=
    ((CategoryTheory.Under.forget X).mapCocone
      ((colimit.cocone (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι)).whisker e.inverse)).extend
        ((CategoryTheory.Under.forget X).mapIso isoObj.symm).hom
  let hc : IsColimit cBase :=
    IsColimit.extendIso _ (isColimitOfPreserves (CategoryTheory.Under.forget X)
      ((Functor.Final.isColimitWhiskerEquiv e.inverse _).symm (colimit.isColimit _)))
  -- Spread `u : H_P(f) ⟶ Z` down to a finite stage `j₀` via `PreIndSpreads.{w} P`.
  obtain ⟨j₀, Z₀, u₀, q₀, hpush, hu₀⟩ := P.exists_isPushout_of_isFiltered hc u hu
  let B₀ : J := e.inverse.obj j₀
  have hZ₀_mem : P (B₀.left.hom ≫ u₀) := P.comp_mem _ _ B₀.left.prop hu₀
  -- Check that `q₀ ≫ v : Z₀ ⟶ Y` commutes with `B₀.left.hom ≫ u₀` and `f`.
  have hc_app_w : ∀ k : J,
      (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) k).right ≫ isoObj.inv.right ≫
        henselizationRight.{w} P f = k.hom.right := by
    intro k
    have hι := Functor.ι_leftKanExtensionObjIsoColimit_inv ι ι Y' k
    have hcomm := congrArg (fun m ↦ (m ≫ (henselizationCounit.{w} P X).app Y').right) hι
    have hdesc : (ι.leftKanExtensionUnit ι).app k.left ≫
        (henselizationFunctor.{w} P X).map k.hom ≫ (henselizationCounit.{w} P X).app Y' =
        k.hom := by
      rw [(henselizationCounit.{w} P X).naturality k.hom]
      have hfac := Functor.descOfIsLeftKanExtension_fac (henselizationFunctor.{w} P X)
        (ι.leftKanExtensionUnit ι) (𝟭 (CategoryTheory.Under X)) (𝟙 ι)
      have happ := congrArg (fun nt : ι ⟶ ι ⋙ 𝟭 _ ↦ nt.app k.left) hfac
      dsimp [henselizationCounit, henselizationFunctor] at happ ⊢
      rw [← Category.assoc, happ, id_comp]
    have hdesc_r := congrArg CommaMorphism.right hdesc
    dsimp [isoObj, henselizationRight, henselizationFunctor] at hcomm hdesc_r ⊢
    rw [Category.assoc, Category.assoc] at hcomm
    exact hcomm.trans hdesc_r
  have hcBase_j₀_w : cBase.ι.app j₀ ≫ henselizationRight.{w} P f = B₀.hom.right := by
    change ((colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) B₀).right ≫
      isoObj.inv.right) ≫ henselizationRight.{w} P f = B₀.hom.right
    rw [Category.assoc]
    exact hc_app_w B₀
  have hB₀_w : B₀.left.hom ≫ B₀.hom.right = f := B₀.hom.w
  have hZ₀_v : (B₀.left.hom ≫ u₀) ≫ (q₀ ≫ v) = f := by
    rw [Category.assoc, ← Category.assoc u₀ q₀ v, ← hpush.w, Category.assoc, hv,
      hcBase_j₀_w, hB₀_w]
  let Z₀Obj : P.Under ⊤ X := MorphismProperty.Under.mk (P := P) (Q := ⊤) (B₀.left.hom ≫ u₀) hZ₀_mem
  let Z₀Arrow : J := CategoryTheory.CostructuredArrow.mk (Y := Z₀Obj)
    (CategoryTheory.Under.homMk (q₀ ≫ v) hZ₀_v)
  let α : B₀ ⟶ Z₀Arrow := CategoryTheory.CostructuredArrow.homMk
    (MorphismProperty.Under.homMk u₀ rfl trivial) (by
      ext
      change u₀ ≫ q₀ ≫ v = B₀.hom.right
      rw [← Category.assoc, ← hpush.w, Category.assoc, hv, hcBase_j₀_w])
  let incZ₀ : Z₀ ⟶ henselizationObj.{w} P f :=
    (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) Z₀Arrow).right ≫ isoObj.inv.right
  have hinc_comm : u₀ ≫ incZ₀ = cBase.ι.app j₀ := by
    have hnat := colimit.w (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) α
    have hr := congrArg CommaMorphism.right hnat
    change u₀ ≫ (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) Z₀Arrow).right =
      (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) B₀).right at hr
    dsimp [incZ₀, cBase, Cocone.extend, Functor.mapCocone, Cocone.functoriality,
      Cocone.whisker, B₀]
    rw [← Category.assoc, hr]
  -- Induce the retraction `s : Z ⟶ H_P(f)` from the pushout `Z ≅ H_P(f) ⨿_{B₀} Z₀`.
  let s : Z ⟶ henselizationObj.{w} P f :=
    hpush.desc (𝟙 (henselizationObj.{w} P f)) incZ₀
      (by
        change cBase.ι.app j₀ ≫ 𝟙 _ = u₀ ≫ incZ₀
        rw [Category.comp_id, hinc_comm])
  refine ⟨s, hpush.inl_desc _ _ _, ?_⟩
  refine hpush.hom_ext ?_ ?_
  · rw [← Category.assoc, hpush.inl_desc, hv]
    exact Category.id_comp _
  · rw [← Category.assoc, hpush.inr_desc]
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact hc_app_w Z₀Arrow

/-- **Factorization data** `(ind.{w} P, P.rlp)` for any morphism `f : X ⟶ Y` in `C`,
constructed via the pointwise left Kan extension `henselizationFunctor.{w} P X`. -/
noncomputable def mapFactorizationData_ind_rlp {X Y : C} (f : X ⟶ Y) :
    MapFactorizationData (ind.{w} P) P.rlp f where
  Z := henselizationObj.{w} P f
  i := henselizationLeft.{w} P f
  p := henselizationRight.{w} P f
  fac := henselizationLeft_comp_right P f
  hi := ind_henselizationLeft P f
  hp := rlp_henselizationRight P f

instance hasFactorization_ind_rlp : HasFactorization (ind.{w} P) P.rlp where
  nonempty_mapFactorizationData f := ⟨mapFactorizationData_ind_rlp P f⟩

/-- **Exact left lifting class**: `P.rlp.llp = ind.{w} P`.
Because lifts against `P.rlp` are unique, any `f ∈ P.rlp.llp` has isomorphic right factor
`ρ_f : H_P(f) ≅ Y`, so `f ∈ ind.{w} P` without requiring retract stability as an axiom. -/
lemma rlp_llp_eq_ind : P.rlp.llp = ind.{w} P := by
  refine le_antisymm ?_ ind_le_rlp_llp
  intro X Y f hf
  haveI : HasLiftingProperty f (henselizationRight.{w} P f) :=
    hf (henselizationRight.{w} P f) (rlp_henselizationRight P f)
  have hsq : CommSq (henselizationLeft.{w} P f) f (henselizationRight.{w} P f) (𝟙 Y) :=
    ⟨by simp⟩
  let r : Y ⟶ henselizationObj.{w} P f := hsq.lift
  have hr1 : f ≫ r = henselizationLeft.{w} P f := hsq.fac_left
  have hr2 : r ≫ henselizationRight.{w} P f = 𝟙 Y := hsq.fac_right
  have hr_left : henselizationRight.{w} P f ≫ r = 𝟙 (henselizationObj.{w} P f) := by
    refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight P f) (ind_henselizationLeft P f) ?_ ?_
    · rw [← Category.assoc, henselizationLeft_comp_right, hr1, comp_id]
    · rw [Category.assoc, hr2, comp_id, id_comp]
  haveI : IsIso (henselizationRight.{w} P f) := ⟨⟨r, hr_left, hr2⟩⟩
  rw [← henselizationLeft_comp_right P f, (ind.{w} P).cancel_right_of_respectsIso]
  exact ind_henselizationLeft P f

/-- **Orthogonal / Weak Factorization System**: `(ind.{w} P, P.rlp)` is a weak factorization
system on `C` (and in fact an orthogonal factorization system, since all lifts are unique by
`existsUnique_lift_of_ind_of_rlp`). -/
instance isWeakFactorizationSystem_ind_rlp :
    IsWeakFactorizationSystem (ind.{w} P) P.rlp where
  rlp := rlp_ind_eq
  llp := rlp_llp_eq_ind P

/-- **Universal property in `Over Y` (Reflector onto `P.rlp.Over ⊤ Y`)**:
for any factorization `f = φ ≫ g` with `g : S ⟶ Y` in `P.rlp`, there is a unique morphism
`ψ : H_P(f) ⟶ S` over `Y` under `X`. -/
lemma existsUnique_lift_over {X Y S : C} (f : X ⟶ Y) (φ : X ⟶ S) (g : S ⟶ Y)
    (hg : P.rlp g) (hcomm : φ ≫ g = f) :
    ∃! ψ : henselizationObj.{w} P f ⟶ S,
      henselizationLeft.{w} P f ≫ ψ = φ ∧ ψ ≫ g = henselizationRight.{w} P f :=
  existsUnique_lift_of_ind_of_rlp hg (ind_henselizationLeft P f)
    (by rw [henselizationLeft_comp_right, hcomm])

/-- **Universal property in `Under X` (Coreflector onto `(ind.{w} P).Under ⊤ X`)**:
for any factorization `f = u ≫ v` with `u : X ⟶ D` in `ind.{w} P`, there is a unique morphism
`ψ : D ⟶ H_P(f)` under `X` over `Y`. -/
lemma existsUnique_lift_under {X Y D : C} (f : X ⟶ Y) (u : X ⟶ D) (v : D ⟶ Y)
    (hu : ind.{w} P u) (hcomm : u ≫ v = f) :
    ∃! ψ : D ⟶ henselizationObj.{w} P f,
      u ≫ ψ = henselizationLeft.{w} P f ∧ ψ ≫ henselizationRight.{w} P f = v :=
  existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight P f) hu
    (by rw [hcomm, henselizationLeft_comp_right])

/-- `f : X ⟶ Y` is in `P.rlp` (`P`-Henselian) if and only if `λ_f : X ⟶ H_P(f)` is an
isomorphism. -/
lemma rlp_iff_isIso_henselizationLeft {X Y : C} (f : X ⟶ Y) :
    P.rlp f ↔ IsIso (henselizationLeft.{w} P f) := by
  constructor
  · intro hf
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := existsUnique_lift_over P f (𝟙 X) f hf (id_comp f)
    have hr_right : henselizationLeft.{w} P f ≫ r = 𝟙 X := hr1
    have hr_left : r ≫ henselizationLeft.{w} P f = 𝟙 (henselizationObj.{w} P f) := by
      refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight P f)
        (ind_henselizationLeft P f) ?_ ?_
      · rw [← Category.assoc, hr_right, id_comp, comp_id]
      · rw [Category.assoc, henselizationLeft_comp_right, hr2, id_comp]
    exact ⟨⟨r, hr_right, hr_left⟩⟩
  · intro _
    rw [← henselizationLeft_comp_right P f]
    exact P.rlp.comp_mem _ _ (rlp_of_isIso P _) (rlp_henselizationRight P f)

/-- `f : X ⟶ Y` is in `ind.{w} P` if and only if `ρ_f : H_P(f) ⟶ Y` is an isomorphism. -/
lemma ind_iff_isIso_henselizationRight {X Y : C} (f : X ⟶ Y) :
    ind.{w} P f ↔ IsIso (henselizationRight.{w} P f) := by
  constructor
  · intro hf
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := existsUnique_lift_under P f f (𝟙 Y) hf (comp_id f)
    have hr_left : henselizationRight.{w} P f ≫ r = 𝟙 (henselizationObj.{w} P f) := by
      refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight P f)
        (ind_henselizationLeft P f) ?_ ?_
      · rw [← Category.assoc, henselizationLeft_comp_right, hr1, comp_id]
      · rw [Category.assoc, hr2, comp_id, id_comp]
    exact ⟨⟨r, hr_left, hr2⟩⟩
  · intro _
    rw [← henselizationLeft_comp_right P f, (ind.{w} P).cancel_right_of_respectsIso]
    exact ind_henselizationLeft P f

/-- Functoriality on `Arrow C`: any commutative square `φ : f ⟶ g` induces a unique morphism
`henselizationMap P φ : H_P(f) ⟶ H_P(g)` compatible with the left and right factors. -/
noncomputable def henselizationMap {f g : Arrow C} (φ : f ⟶ g) :
    henselizationObj.{w} P f.hom ⟶ henselizationObj.{w} P g.hom :=
  (existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight P g.hom)
    (ind_henselizationLeft P f.hom)
    (by
      rw [← Category.assoc, henselizationLeft_comp_right, ← φ.w,
        Category.assoc, henselizationLeft_comp_right])).choose

@[reassoc (attr := simp)]
lemma henselizationLeft_comp_map {f g : Arrow C} (φ : f ⟶ g) :
    henselizationLeft.{w} P f.hom ≫ henselizationMap.{w} P φ =
      φ.left ≫ henselizationLeft.{w} P g.hom :=
  (existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight P g.hom)
    (ind_henselizationLeft P f.hom)
    (by
      rw [← Category.assoc, henselizationLeft_comp_right, ← φ.w,
        Category.assoc, henselizationLeft_comp_right])).choose_spec.1.1

@[reassoc (attr := simp)]
lemma henselizationMap_comp_right {f g : Arrow C} (φ : f ⟶ g) :
    henselizationMap.{w} P φ ≫ henselizationRight.{w} P g.hom =
      henselizationRight.{w} P f.hom ≫ φ.right :=
  (existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight P g.hom)
    (ind_henselizationLeft P f.hom)
    (by
      rw [← Category.assoc, henselizationLeft_comp_right, ← φ.w,
        Category.assoc, henselizationLeft_comp_right])).choose_spec.1.2

/-- Functorial factorization data for `(ind.{w} P, P.rlp)` on `Arrow C`. -/
noncomputable def functorialFactorizationData_ind_rlp :
    FunctorialFactorizationData (ind.{w} P) P.rlp where
  Z :=
    { obj := fun f ↦ henselizationObj.{w} P f.hom
      map := fun φ ↦ henselizationMap.{w} P φ
      map_id := fun f ↦ by
        refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight P f.hom)
          (ind_henselizationLeft P f.hom) ?_ ?_
        · simp
        · simp
      map_comp := fun {f g h} φ ψ ↦ by
        refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight P h.hom)
          (ind_henselizationLeft P f.hom) ?_ ?_
        · simp [Category.assoc]
        · simp [Category.assoc] }
  i :=
    { app := fun f ↦ henselizationLeft.{w} P f.hom
      naturality := fun _ _ φ ↦ (henselizationLeft_comp_map P φ).symm }
  p :=
    { app := fun f ↦ henselizationRight.{w} P f.hom
      naturality := fun _ _ φ ↦ henselizationMap_comp_right P φ }
  fac := by
    ext f
    exact henselizationLeft_comp_right P f.hom
  hi f := ind_henselizationLeft P f.hom
  hp f := rlp_henselizationRight P f.hom

end KanExtension

end MorphismProperty

end CategoryTheory
