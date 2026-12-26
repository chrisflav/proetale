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

Given an arbitrary category `C` and a morphism property `P : MorphismProperty C`, we develop the
general categorical theory of **`P`-Henselian morphisms (`P.rlp`)** and **generalized
`P`-Henselization** as a **pointwise left Kan extension (density comonad)** and **orthogonal
factorization system** `(ind.{w} P, P.rlp)`, assuming at each step only the minimal hypotheses
on `P` and `C`:

1. **Right orthogonality (`P.rlp`)**:
   - Under `[P.HasPushouts] [P.IsStableUnderCobaseChange]`, `f : X ⟶ Y` belongs to `P.rlp` iff
     every `P`-morphism `u : X ⟶ Z` over `Y` admits a retraction (`rlp_iff_exists_retraction`).
   - Adding `[P.ContainsIdentities] [P.HasOfPrecompProperty P]` implies that codiagonals of
     `P`-morphisms lie in `P` (`codiag_mem`; conversely `hasOfPrecompProperty_of_codiag`),
     yielding **unique lifts** against `P` and `ind.{w} P` (`existsUnique_lift_of_rlp`,
     `existsUnique_lift_of_ind_of_rlp`), `(ind.{w} P).rlp = P.rlp` (`rlp_ind_eq`), and right
     cancellation for `P.rlp` (`rlp_of_comp`).
2. **Pointwise Left Kan Extension / Density Comonad**:
   - Whenever `ι_X := P.Under.forget ⊤ X : P.Under ⊤ X ⥤ Under X` admits a left Kan extension
     along itself, we define `henselizationFunctor P X := ι_X.leftKanExtension ι_X` (the
     **density comonad** of `ι_X`), its counit `henselizationCounit P X`, and the resulting
     factorization `f = λ_f ≫ ρ_f` via `henselizationObj`, `henselizationLeft`, and
     `henselizationRight`.
   - Under `[P.HasPushouts] [P.IsMultiplicative] [P.IsStableUnderCobaseChange]` and
     `[P.HasOfPrecompProperty P]`, the comma category `CostructuredArrow ι_X Y` is filtered
     (`isFiltered_costructuredArrow_under`); if moreover `P.Under ⊤ X` is essentially `w`-small
     and `C` is locally `w`-small with `w`-small filtered colimits, then `ι_X` admits a pointwise
     left Kan extension (`hasPointwiseLeftKanExtension_underForget`), `λ_f` lies in `ind.{w} P`
     (`ind_henselizationLeft`), and `(H_P(f), ρ_f)` is initial among factorizations of `f` through
     a `P.rlp` morphism (`existsUnique_lift_over`).
3. **Orthogonal Factorization System**:
   - Adding `[PreIndSpreads.{w} P]`, the right factor `ρ_f` belongs to `P.rlp`
     (`rlp_henselizationRight`), `(H_P(f), λ_f)` is terminal among factorizations of `f` through
     an `ind.{w} P` morphism (`existsUnique_lift_under`), `P.rlp f ↔ IsIso λ_f`, and
     `ind.{w} P f ↔ IsIso ρ_f`.
   - Because lifts are unique, `P.rlp.llp = ind.{w} P` (`rlp_llp_eq_ind`) without assuming
     retract stability, so `(ind.{w} P, P.rlp)` is a weak factorization system
     (`isWeakFactorizationSystem_ind_rlp`) with unique lifts — an **orthogonal factorization
     system** — equipped with functorial factorization data
     (`functorialFactorizationData_ind_rlp`).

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

section OrthogonalLifting

variable {P : MorphismProperty C}

/-- A morphism `f : X ⟶ Y` has the right lifting property against `P` if and only if every
`P`-morphism `u : X ⟶ Z` equipped with `v : Z ⟶ Y` satisfying `u ≫ v = f` admits a retraction
`s : Z ⟶ X` with `u ≫ s = 𝟙 X` and `s ≫ f = v`. -/
lemma rlp_iff_exists_retraction [P.HasPushouts] [P.IsStableUnderCobaseChange]
    {X Y : C} {f : X ⟶ Y} :
    P.rlp f ↔ ∀ {Z : C} (u : X ⟶ Z), P u → ∀ (v : Z ⟶ Y), u ≫ v = f →
      ∃ s : Z ⟶ X, u ≫ s = 𝟙 X ∧ s ≫ f = v := by
  constructor
  · intro hf Z u hu v hv
    have : HasLiftingProperty u f := hf u hu
    have hsq : CommSq (𝟙 X) u f v := ⟨by simp [hv]⟩
    exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
  · intro hf A B u hu
    refine ⟨fun {φ} {v} sq ↦ ?_⟩
    have : HasPushout u φ := P.hasPushout φ hu
    have hQ : P (pushout.inr u φ) := P.pushout_inr u φ hu
    let vQ : pushout u φ ⟶ Y := pushout.desc v f sq.w.symm
    have hvQ : pushout.inr u φ ≫ vQ = f := pushout.inr_desc v f sq.w.symm
    obtain ⟨s, hs1, hs2⟩ := hf (pushout.inr u φ) hQ vQ hvQ
    exact CommSq.HasLift.mk'
      { l := pushout.inl u φ ≫ s
        fac_left := by rw [← Category.assoc, pushout.condition, Category.assoc, hs1, comp_id]
        fac_right := by rw [Category.assoc, hs2, pushout.inl_desc] }

/-- If `P` contains identities, is stable under cobase change, and has the of-precomp property
with respect to itself, then the codiagonal `pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y`
of any `P`-morphism `f : X ⟶ Y` lies in `P`. -/
lemma codiag_mem [P.ContainsIdentities] [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {X Y : C} (f : X ⟶ Y) [HasPushout f f] (hf : P f) :
    P (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y) :=
  P.of_precomp (pushout.inl f f) _ (P.pushout_inl f f hf) (by simpa using P.id_mem Y)

/-- Conversely, if `P` is stable under composition, has pushouts, is stable under cobase change,
and is closed under codiagonals, then `P` has the of-precomp property with respect to itself
(dual to `hasOfPostcompProperty_iff_le_diagonal`). -/
lemma hasOfPrecompProperty_of_codiag [P.HasPushouts] [P.IsStableUnderComposition]
    [P.IsStableUnderCobaseChange]
    (h : ∀ {X Y : C} (f : X ⟶ Y) [HasPushout f f],
      P f → P (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y)) :
    P.HasOfPrecompProperty P where
  of_precomp {X Y Z} f g hf hfg := by
    have : HasPushout f f := P.hasPushout f hf
    have : HasPushout (f ≫ g) f := P.hasPushout f hfg
    let p₁ : Z ⟶ pushout (f ≫ g) f := pushout.inl (f ≫ g) f
    let p₂ : Y ⟶ pushout (f ≫ g) f := pushout.inr (f ≫ g) f
    let q : pushout (f ≫ g) f ⟶ Z := pushout.desc (𝟙 Z) g (by simp)
    have hg : g = p₂ ≫ q := by simp [p₂, q]
    let u : pushout f f ⟶ pushout (f ≫ g) f :=
      pushout.desc (g ≫ p₁) p₂ (by rw [← Category.assoc]; exact pushout.condition)
    let codiag : pushout f f ⟶ Y := pushout.desc (𝟙 Y) (𝟙 Y) rfl
    have hsq : IsPushout u codiag q g := by
      refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk ?_ ?_ ?_ ?_ ?_)
      · apply pushout.hom_ext
        · simp [codiag, u, p₁]
        · simp [codiag, u, p₂]
      · exact fun s ↦ p₁ ≫ s.inl
      · intro s
        apply pushout.hom_ext
        · simp [p₁]
        · have h1 := pushout.inl f f ≫= s.condition
          have h2 := pushout.inr f f ≫= s.condition
          simp only [codiag, u, ← Category.assoc, pushout.inl_desc, pushout.inr_desc,
            id_comp] at h1 h2
          simpa [p₂, q, Category.assoc] using h1.trans h2.symm
      · intro s
        have h1 := pushout.inl f f ≫= s.condition
        simpa [codiag, u, Category.assoc] using h1
      · intro s m hm1 _
        have h1 := p₁ ≫= hm1
        simpa [p₁, q] using h1
    rw [hg]
    exact P.comp_mem _ _ (P.pushout_inr (f ≫ g) f hfg) (P.of_isPushout hsq (h f hf))

/-- **Uniqueness of lifts against `P`**: if `P.rlp f` and `P u`, then any two lifts of the same
commutative square are equal. -/
lemma eq_of_comp_eq_of_rlp [P.HasPushouts] [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
    {u : A ⟶ B} (hu : P u) {g₁ g₂ : B ⟶ X}
    (hA : u ≫ g₁ = u ≫ g₂) (hY : g₁ ≫ f = g₂ ≫ f) :
    g₁ = g₂ := by
  have : HasPushout u u := P.hasPushout u hu
  let codiag : pushout u u ⟶ B := pushout.desc (𝟙 B) (𝟙 B) rfl
  have hcod : P codiag := codiag_mem u hu
  let pair : pushout u u ⟶ X := pushout.desc g₁ g₂ hA
  have hsq : CommSq pair codiag f (g₁ ≫ f) :=
    ⟨pushout.hom_ext (by simp [codiag, pair]) (by simp [codiag, pair, hY])⟩
  have : HasLiftingProperty codiag f := hf codiag hcod
  have h1 : g₁ = hsq.lift := by
    calc g₁ = pushout.inl u u ≫ pair := by simp [pair]
      _ = pushout.inl u u ≫ (codiag ≫ hsq.lift) := by rw [hsq.fac_left]
      _ = (pushout.inl u u ≫ codiag) ≫ hsq.lift := by rw [← Category.assoc]
      _ = hsq.lift := by simp [codiag]
  have h2 : g₂ = hsq.lift := by
    calc g₂ = pushout.inr u u ≫ pair := by simp [pair]
      _ = pushout.inr u u ≫ (codiag ≫ hsq.lift) := by rw [hsq.fac_left]
      _ = (pushout.inr u u ≫ codiag) ≫ hsq.lift := by rw [← Category.assoc]
      _ = hsq.lift := by simp [codiag]
  exact h1.trans h2.symm

/-- **Unique right lifting property against `P`**. -/
lemma existsUnique_lift_of_rlp [P.HasPushouts] [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
    {u : A ⟶ B} (hu : P u) {φ : A ⟶ X} {v : B ⟶ Y} (hsq : u ≫ v = φ ≫ f) :
    ∃! g : B ⟶ X, u ≫ g = φ ∧ g ≫ f = v := by
  have : HasLiftingProperty u f := hf u hu
  have sq : CommSq φ u f v := ⟨hsq.symm⟩
  refine ⟨sq.lift, ⟨sq.fac_left, sq.fac_right⟩, fun g' ⟨hg'1, hg'2⟩ ↦ ?_⟩
  exact eq_of_comp_eq_of_rlp hf hu (hg'1.trans sq.fac_left.symm) (hg'2.trans sq.fac_right.symm)

/-- **Uniqueness of lifts against `ind.{w} P`**. -/
lemma eq_of_comp_ind_eq_of_rlp [P.HasPushouts] [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
    {u : A ⟶ B} (hu : ind.{w} P u) {g₁ g₂ : B ⟶ X}
    (hA : u ≫ g₁ = u ≫ g₂) (hY : g₁ ≫ f = g₂ ≫ f) :
    g₁ = g₂ := by
  obtain ⟨J, _, _, D, t, s, hs_colim, hts⟩ := hu
  refine hs_colim.hom_ext fun j ↦ ?_
  refine eq_of_comp_eq_of_rlp hf (hts j).1 ?_ ?_
  · rw [← Category.assoc, ← Category.assoc, (hts j).2, hA]
  · rw [Category.assoc, Category.assoc, hY]

/-- **Unique right lifting property against `ind.{w} P`**. -/
lemma existsUnique_lift_of_ind_of_rlp [P.HasPushouts] [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {A B X Y : C} {f : X ⟶ Y} (hf : P.rlp f)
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

lemma ind_le_rlp_llp [P.HasPushouts] [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] :
    ind.{w} P ≤ P.rlp.llp := by
  intro A B u hu X Y f hf
  refine ⟨fun {φ} {v} sq ↦ ?_⟩
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := existsUnique_lift_of_ind_of_rlp hf hu sq.w.symm
  exact CommSq.HasLift.mk' { l := g, fac_left := hg1, fac_right := hg2 }

@[simp]
lemma rlp_ind_eq [P.HasPushouts] [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] :
    (ind.{w} P).rlp = P.rlp := by
  refine le_antisymm ?_ ?_
  · intro X Y f hf A B u hu
    exact hf u (le_ind.{w} P u hu)
  · rw [← le_llp_iff_le_rlp]
    exact ind_le_rlp_llp

/-- **Right cancellation for `P.rlp`**: if `f ≫ g` and `g` lie in `P.rlp`, then `f` lies in
`P.rlp`. -/
lemma rlp_of_comp [P.HasPushouts] [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : P.rlp (f ≫ g)) (hg : P.rlp g) : P.rlp f := by
  intro A B u hu
  refine ⟨fun {φ} {v} sq ↦ ?_⟩
  have : HasLiftingProperty u (f ≫ g) := hfg u hu
  have sq' : CommSq φ u (f ≫ g) (v ≫ g) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine CommSq.HasLift.mk'
    { l := sq'.lift
      fac_left := sq'.fac_left
      fac_right := eq_of_comp_eq_of_rlp hg hu ?_ ?_ }
  · rw [← Category.assoc, sq'.fac_left, sq.w]
  · rw [Category.assoc, sq'.fac_right]

end OrthogonalLifting

section KanExtension

variable (P : MorphismProperty C)

/-- For a fixed source `X : C`, the category of `P`-morphisms out of `X` equipped with a
factorization of `f : X ⟶ Y` is the costructured arrow category
`CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) (Under.mk f)`.
We show it is filtered. -/
instance isFiltered_costructuredArrow_under [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {X : C} (Y : CategoryTheory.Under X) :
    IsFiltered (CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y) where
  nonempty :=
    ⟨CategoryTheory.CostructuredArrow.mk
      (Y := MorphismProperty.Under.mk (P := P) (Q := ⊤) (𝟙 X) (P.id_mem X))
      (CategoryTheory.Under.homMk Y.hom (id_comp _))⟩
  cocone_objs A B := by
    have : HasPushout A.left.hom B.left.hom := P.hasPushout B.left.hom A.left.prop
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
    have : HasPushout uA uA := P.hasPushout uA A.left.prop
    let codiag : pushout uA uA ⟶ A.left.right := pushout.desc (𝟙 _) (𝟙 _) rfl
    have hcod : P codiag := codiag_mem uA A.left.prop
    have hαw : uA ≫ α.left.right = B.left.hom := by simp [uA]
    have hβw : uA ≫ β.left.right = B.left.hom := by simp [uA]
    let pair : pushout uA uA ⟶ B.left.right :=
      pushout.desc α.left.right β.left.right (hαw.trans hβw.symm)
    have : HasPushout codiag pair := P.hasPushout pair hcod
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

instance locallySmall_under [LocallySmall.{w} C] (X : C) :
    LocallySmall.{w} (CategoryTheory.Under X) :=
  ⟨fun _ _ ↦ small_of_injective (CategoryTheory.Under.forget X).map_injective⟩

/-- The comma category `CostructuredArrow F Y` is essentially `w`-small whenever `D` is
essentially `w`-small and `C` is locally `w`-small. -/
instance essentiallySmall_costructuredArrow {D : Type*} [Category* D]
    [EssentiallySmall.{w} D] [LocallySmall.{w} C] (F : D ⥤ C) (Y : C) :
    EssentiallySmall.{w} (CategoryTheory.CostructuredArrow F Y) := by
  obtain ⟨D₀, _, ⟨e⟩⟩ := EssentiallySmall.equiv_smallCategory (C := D)
  let eq : CategoryTheory.CostructuredArrow (e.inverse ⋙ F) Y ⥤
      CategoryTheory.CostructuredArrow F Y :=
    CategoryTheory.Comma.map (F₂ := 𝟭 _) (Functor.rightUnitor _).inv (𝟙 _)
  have : eq.IsEquivalence := CategoryTheory.Comma.isEquivalenceMap _ _
  let f : CategoryTheory.CostructuredArrow (e.inverse ⋙ F) Y →
      Σ d : D₀, (F.obj (e.inverse.obj d) ⟶ Y) :=
    fun x ↦ ⟨x.left, x.hom⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x1, ⟨⟨⟩⟩, x3⟩ ⟨y1, ⟨⟨⟩⟩, y3⟩ h
    obtain rfl : x1 = y1 := congrArg Sigma.fst h
    congr
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  have : Small.{w} (CategoryTheory.CostructuredArrow (e.inverse ⋙ F) Y) :=
    small_of_injective hf_inj
  have : LocallySmall.{w} (CategoryTheory.CostructuredArrow (e.inverse ⋙ F) Y) :=
    ⟨fun _ _ ↦ small_of_injective (CategoryTheory.CostructuredArrow.proj _ _).map_injective⟩
  have : EssentiallySmall.{w} (CategoryTheory.CostructuredArrow (e.inverse ⋙ F) Y) :=
    essentiallySmall_of_small_of_locallySmall _
  exact essentiallySmall_of_fully_faithful.{w} eq.asEquivalence.inverse

/-- The inclusion `MorphismProperty.Under.forget P ⊤ X : P.Under ⊤ X ⥤ Under X` admits a
**pointwise left Kan extension** along itself (the **density comonad** of
`MorphismProperty.Under.forget P ⊤ X`) whenever the comma categories are filtered and
essentially `w`-small and `C` has `w`-small filtered colimits. -/
lemma hasPointwiseLeftKanExtension_underForget [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    [LocallySmall.{w} C] [HasFilteredColimitsOfSize.{w, w} C]
    (X : C) [EssentiallySmall.{w} (P.Under ⊤ X)] :
    (MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X) := by
  intro Y
  dsimp [Functor.HasPointwiseLeftKanExtensionAt]
  let J := CategoryTheory.CostructuredArrow (MorphismProperty.Under.forget P ⊤ X) Y
  let e : J ≌ SmallModel.{w} J := equivSmallModel.{w} J
  have : IsFiltered (SmallModel.{w} J) := IsFiltered.of_equivalence e
  have : HasColimitsOfShape (SmallModel.{w} J) (CategoryTheory.Under X) := inferInstance
  exact hasColimit_of_equivalence_comp e.symm

instance hasPointwiseLeftKanExtension_underForget_self [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    [HasFilteredColimits C] (X : C) [EssentiallySmall.{v} (P.Under ⊤ X)] :
    (MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X) :=
  hasPointwiseLeftKanExtension_underForget.{v} P X

/-- The **generalized `P`-Henselization functor** on `Under X` is literally the left Kan
extension `Lan_{ι_X}(ι_X)` (the **density comonad** of `ι_X : P.Under ⊤ X ⥤ Under X`). -/
noncomputable def henselizationFunctor (X : C)
    [(MorphismProperty.Under.forget P ⊤ X).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    CategoryTheory.Under X ⥤ CategoryTheory.Under X :=
  (MorphismProperty.Under.forget P ⊤ X).leftKanExtension (MorphismProperty.Under.forget P ⊤ X)

instance isLeftKanExtension_henselizationFunctor (X : C)
    [(MorphismProperty.Under.forget P ⊤ X).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    (henselizationFunctor P X).IsLeftKanExtension
      ((MorphismProperty.Under.forget P ⊤ X).leftKanExtensionUnit
        (MorphismProperty.Under.forget P ⊤ X)) := by
  dsimp [henselizationFunctor]
  infer_instance

/-- The canonical counit `ε : Lan_{ι_X}(ι_X) ⟶ 𝟭 (Under X)` of the density comonad, induced by
the universal property of the left Kan extension applied to the identity extension
`(𝟭 (Under X), 𝟙 ι_X)`. -/
noncomputable def henselizationCounit (X : C)
    [(MorphismProperty.Under.forget P ⊤ X).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    henselizationFunctor P X ⟶ 𝟭 (CategoryTheory.Under X) :=
  Functor.descOfIsLeftKanExtension (henselizationFunctor P X)
    ((MorphismProperty.Under.forget P ⊤ X).leftKanExtensionUnit
      (MorphismProperty.Under.forget P ⊤ X))
    (𝟭 (CategoryTheory.Under X)) (𝟙 (MorphismProperty.Under.forget P ⊤ X))

/-- The generalized `P`-Henselization object `H_P(f)` of a morphism `f : X ⟶ Y` in `C`. -/
noncomputable def henselizationObj {X Y : C} (f : X ⟶ Y)
    [(MorphismProperty.Under.forget P ⊤ X).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] : C :=
  ((henselizationFunctor P X).obj (CategoryTheory.Under.mk f)).right

/-- The left factor `λ_f : X ⟶ H_P(f)` of the Henselization factorization of `f : X ⟶ Y`. -/
noncomputable def henselizationLeft {X Y : C} (f : X ⟶ Y)
    [(MorphismProperty.Under.forget P ⊤ X).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] : X ⟶ henselizationObj P f :=
  ((henselizationFunctor P X).obj (CategoryTheory.Under.mk f)).hom

/-- The right factor `ρ_f : H_P(f) ⟶ Y` of the Henselization factorization of `f : X ⟶ Y`. -/
noncomputable def henselizationRight {X Y : C} (f : X ⟶ Y)
    [(MorphismProperty.Under.forget P ⊤ X).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] : henselizationObj P f ⟶ Y :=
  ((henselizationCounit P X).app (CategoryTheory.Under.mk f)).right

@[reassoc (attr := simp)]
lemma henselizationLeft_comp_right {X Y : C} (f : X ⟶ Y)
    [(MorphismProperty.Under.forget P ⊤ X).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    henselizationLeft P f ≫ henselizationRight P f = f :=
  ((henselizationCounit P X).app (CategoryTheory.Under.mk f)).w

/-- The left factor `λ_f : X ⟶ H_P(f)` belongs to `ind.{w} P`. -/
lemma ind_henselizationLeft [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [LocallySmall.{w} C]
    {X Y : C} [EssentiallySmall.{w} (P.Under ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    (f : X ⟶ Y) :
    ind.{w} P (henselizationLeft P f) := by
  let ι := MorphismProperty.Under.forget P ⊤ X
  let Y' := CategoryTheory.Under.mk f
  let J := CategoryTheory.CostructuredArrow ι Y'
  let e : J ≌ SmallModel.{w} J := equivSmallModel.{w} J
  have : IsFiltered (SmallModel.{w} J) := IsFiltered.of_equivalence e
  let D : SmallModel.{w} J ⥤ C :=
    e.inverse ⋙ CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι ⋙ CategoryTheory.Under.forget X
  let isoObj : (henselizationFunctor P X).obj Y' ≅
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
        henselizationLeft P f := isoObj.inv.w
    rw [← Category.assoc]
    change ((e.inverse.obj j).left.hom ≫
      (colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) (e.inverse.obj j)).right) ≫
      isoObj.inv.right = _
    rw [h1, h2]

/-- **Universal property in `Over Y` (Reflector onto `P.rlp.Over ⊤ Y`)**:
for any factorization `f = φ ≫ g` with `g : S ⟶ Y` in `P.rlp`, there is a unique morphism
`ψ : H_P(f) ⟶ S` over `Y` under `X`. Note that this does not require `PreIndSpreads`. -/
lemma existsUnique_lift_over [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [LocallySmall.{w} C]
    {X Y S : C} [EssentiallySmall.{w} (P.Under ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    (f : X ⟶ Y) (φ : X ⟶ S) (g : S ⟶ Y)
    (hg : P.rlp g) (hcomm : φ ≫ g = f) :
    ∃! ψ : henselizationObj P f ⟶ S,
      henselizationLeft P f ≫ ψ = φ ∧ ψ ≫ g = henselizationRight P f :=
  existsUnique_lift_of_ind_of_rlp hg (ind_henselizationLeft.{w} P f)
    (by rw [henselizationLeft_comp_right, hcomm])

/-- The right factor `ρ_f : H_P(f) ⟶ Y` belongs to `P.rlp` (is `P`-Henselian / right orthogonal
to `P`). -/
lemma rlp_henselizationRight [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y : C} [EssentiallySmall.{w} (P.Under ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    (f : X ⟶ Y) :
    P.rlp (henselizationRight P f) := by
  rw [rlp_iff_exists_retraction]
  intro Z u hu v hv
  let ι := MorphismProperty.Under.forget P ⊤ X
  let Y' := CategoryTheory.Under.mk f
  let J := CategoryTheory.CostructuredArrow ι Y'
  let e : J ≌ SmallModel.{w} J := equivSmallModel.{w} J
  have : IsFiltered (SmallModel.{w} J) := IsFiltered.of_equivalence e
  let isoObj : (henselizationFunctor P X).obj Y' ≅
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
        henselizationRight P f = k.hom.right := by
    intro k
    have hι := Functor.ι_leftKanExtensionObjIsoColimit_inv ι ι Y' k
    have hcomm := congrArg (fun m ↦ (m ≫ (henselizationCounit P X).app Y').right) hι
    have hdesc : (ι.leftKanExtensionUnit ι).app k.left ≫
        (henselizationFunctor P X).map k.hom ≫ (henselizationCounit P X).app Y' =
        k.hom := by
      rw [(henselizationCounit P X).naturality k.hom]
      have hfac := Functor.descOfIsLeftKanExtension_fac (henselizationFunctor P X)
        (ι.leftKanExtensionUnit ι) (𝟭 (CategoryTheory.Under X)) (𝟙 ι)
      have happ := congrArg (fun nt : ι ⟶ ι ⋙ 𝟭 _ ↦ nt.app k.left) hfac
      dsimp [henselizationCounit, henselizationFunctor] at happ ⊢
      rw [← Category.assoc, happ, id_comp]
    have hdesc_r := congrArg CommaMorphism.right hdesc
    dsimp [isoObj, henselizationRight, henselizationFunctor] at hcomm hdesc_r ⊢
    rw [Category.assoc, Category.assoc] at hcomm
    exact hcomm.trans hdesc_r
  have hcBase_j₀_w : cBase.ι.app j₀ ≫ henselizationRight P f = B₀.hom.right := by
    change ((colimit.ι (CategoryTheory.CostructuredArrow.proj ι Y' ⋙ ι) B₀).right ≫
      isoObj.inv.right) ≫ henselizationRight P f = B₀.hom.right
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
  let incZ₀ : Z₀ ⟶ henselizationObj P f :=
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
  let s : Z ⟶ henselizationObj P f :=
    hpush.desc (𝟙 (henselizationObj P f)) incZ₀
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
constructed via the pointwise left Kan extension `henselizationFunctor P X`. -/
noncomputable def mapFactorizationData_ind_rlp [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y : C} [EssentiallySmall.{w} (P.Under ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    (f : X ⟶ Y) :
    MapFactorizationData (ind.{w} P) P.rlp f where
  Z := henselizationObj P f
  i := henselizationLeft P f
  p := henselizationRight P f
  fac := henselizationLeft_comp_right P f
  hi := ind_henselizationLeft.{w} P f
  hp := rlp_henselizationRight.{w} P f

instance hasFactorization_ind_rlp [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] [∀ X : C, EssentiallySmall.{w} (P.Under ⊤ X)]
    [∀ X : C, (MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    HasFactorization (ind.{w} P) P.rlp where
  nonempty_mapFactorizationData f := ⟨mapFactorizationData_ind_rlp.{w} P f⟩

/-- **Exact left lifting class**: `P.rlp.llp = ind.{w} P`.
Because lifts against `P.rlp` are unique, any `f ∈ P.rlp.llp` has isomorphic right factor
`ρ_f : H_P(f) ≅ Y`, so `f ∈ ind.{w} P` without requiring retract stability as an axiom. -/
lemma rlp_llp_eq_ind [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] [∀ X : C, EssentiallySmall.{w} (P.Under ⊤ X)]
    [∀ X : C, (MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    P.rlp.llp = ind.{w} P := by
  refine le_antisymm ?_ ind_le_rlp_llp
  intro X Y f hf
  have : HasLiftingProperty f (henselizationRight P f) :=
    hf (henselizationRight P f) (rlp_henselizationRight.{w} P f)
  have hsq : CommSq (henselizationLeft P f) f (henselizationRight P f) (𝟙 Y) :=
    ⟨by simp⟩
  let r : Y ⟶ henselizationObj P f := hsq.lift
  have hr1 : f ≫ r = henselizationLeft P f := hsq.fac_left
  have hr2 : r ≫ henselizationRight P f = 𝟙 Y := hsq.fac_right
  have hr_left : henselizationRight P f ≫ r = 𝟙 (henselizationObj P f) := by
    refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P f)
      (ind_henselizationLeft.{w} P f) ?_ ?_
    · rw [← Category.assoc, henselizationLeft_comp_right, hr1, comp_id]
    · rw [Category.assoc, hr2, comp_id, id_comp]
  have : IsIso (henselizationRight P f) := ⟨⟨r, hr_left, hr2⟩⟩
  rw [← henselizationLeft_comp_right P f, (ind.{w} P).cancel_right_of_respectsIso]
  exact ind_henselizationLeft.{w} P f

/-- **Orthogonal / Weak Factorization System**: `(ind.{w} P, P.rlp)` is a weak factorization
system on `C` (and in fact an orthogonal factorization system, since all lifts are unique by
`existsUnique_lift_of_ind_of_rlp`). -/
instance isWeakFactorizationSystem_ind_rlp [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] [∀ X : C, EssentiallySmall.{w} (P.Under ⊤ X)]
    [∀ X : C, (MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    IsWeakFactorizationSystem (ind.{w} P) P.rlp where
  rlp := rlp_ind_eq
  llp := rlp_llp_eq_ind P

/-- **Universal property in `Under X` (Coreflector onto `(ind.{w} P).Under ⊤ X`)**:
for any factorization `f = u ≫ v` with `u : X ⟶ D` in `ind.{w} P`, there is a unique morphism
`ψ : D ⟶ H_P(f)` under `X` over `Y`. -/
lemma existsUnique_lift_under [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y D : C} [EssentiallySmall.{w} (P.Under ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    (f : X ⟶ Y) (u : X ⟶ D) (v : D ⟶ Y)
    (hu : ind.{w} P u) (hcomm : u ≫ v = f) :
    ∃! ψ : D ⟶ henselizationObj P f,
      u ≫ ψ = henselizationLeft P f ∧ ψ ≫ henselizationRight P f = v :=
  existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight.{w} P f) hu
    (by rw [hcomm, henselizationLeft_comp_right])

/-- `f : X ⟶ Y` is in `P.rlp` (`P`-Henselian) if and only if `λ_f : X ⟶ H_P(f)` is an
isomorphism. -/
lemma rlp_iff_isIso_henselizationLeft [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y : C} [EssentiallySmall.{w} (P.Under ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    (f : X ⟶ Y) :
    P.rlp f ↔ IsIso (henselizationLeft P f) := by
  constructor
  · intro hf
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := existsUnique_lift_over.{w} P f (𝟙 X) f hf (id_comp f)
    have hr_right : henselizationLeft P f ≫ r = 𝟙 X := hr1
    have hr_left : r ≫ henselizationLeft P f = 𝟙 (henselizationObj P f) := by
      refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P f)
        (ind_henselizationLeft.{w} P f) ?_ ?_
      · rw [← Category.assoc, hr_right, id_comp, comp_id]
      · rw [Category.assoc, henselizationLeft_comp_right, hr2, id_comp]
    exact ⟨⟨r, hr_right, hr_left⟩⟩
  · intro _
    rw [← henselizationLeft_comp_right P f]
    exact P.rlp.comp_mem _ _ (rlp_of_isIso P _) (rlp_henselizationRight.{w} P f)

/-- `f : X ⟶ Y` is in `ind.{w} P` if and only if `ρ_f : H_P(f) ⟶ Y` is an isomorphism. -/
lemma ind_iff_isIso_henselizationRight [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y : C} [EssentiallySmall.{w} (P.Under ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    (f : X ⟶ Y) :
    ind.{w} P f ↔ IsIso (henselizationRight P f) := by
  constructor
  · intro hf
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := existsUnique_lift_under.{w} P f f (𝟙 Y) hf (comp_id f)
    have hr_left : henselizationRight P f ≫ r = 𝟙 (henselizationObj P f) := by
      refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P f)
        (ind_henselizationLeft.{w} P f) ?_ ?_
      · rw [← Category.assoc, henselizationLeft_comp_right, hr1, comp_id]
      · rw [Category.assoc, hr2, comp_id, id_comp]
    exact ⟨⟨r, hr_left, hr2⟩⟩
  · intro _
    rw [← henselizationLeft_comp_right P f, (ind.{w} P).cancel_right_of_respectsIso]
    exact ind_henselizationLeft.{w} P f

/-- Functoriality on `Arrow C`: any commutative square `φ : Arrow.mk f ⟶ Arrow.mk g` induces a
unique morphism `henselizationMap P φ : H_P(f) ⟶ H_P(g)` compatible with the left and right
factors. -/
noncomputable def henselizationMap [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [EssentiallySmall.{w} (P.Under ⊤ X)] [EssentiallySmall.{w} (P.Under ⊤ X')]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X').HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X')]
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) :
    henselizationObj P f ⟶ henselizationObj P g :=
  (existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight.{w} P g)
    (ind_henselizationLeft.{w} P f)
    (show henselizationLeft P f ≫ (henselizationRight P f ≫ φ.right) =
        (φ.left ≫ henselizationLeft P g) ≫ henselizationRight P g by
      rw [← Category.assoc, henselizationLeft_comp_right, Category.assoc,
        henselizationLeft_comp_right]
      exact φ.w.symm)).choose

@[reassoc (attr := simp)]
lemma henselizationLeft_comp_map [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [EssentiallySmall.{w} (P.Under ⊤ X)] [EssentiallySmall.{w} (P.Under ⊤ X')]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X').HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X')]
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) :
    henselizationLeft P f ≫ henselizationMap.{w} P φ =
      φ.left ≫ henselizationLeft P g :=
  (existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight.{w} P g)
    (ind_henselizationLeft.{w} P f)
    (show henselizationLeft P f ≫ (henselizationRight P f ≫ φ.right) =
        (φ.left ≫ henselizationLeft P g) ≫ henselizationRight P g by
      rw [← Category.assoc, henselizationLeft_comp_right, Category.assoc,
        henselizationLeft_comp_right]
      exact φ.w.symm)).choose_spec.1.1

@[reassoc (attr := simp)]
lemma henselizationMap_comp_right [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [EssentiallySmall.{w} (P.Under ⊤ X)] [EssentiallySmall.{w} (P.Under ⊤ X')]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X').HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X')]
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) :
    henselizationMap.{w} P φ ≫ henselizationRight P g =
      henselizationRight P f ≫ φ.right :=
  (existsUnique_lift_of_ind_of_rlp (rlp_henselizationRight.{w} P g)
    (ind_henselizationLeft.{w} P f)
    (show henselizationLeft P f ≫ (henselizationRight P f ≫ φ.right) =
        (φ.left ≫ henselizationLeft P g) ≫ henselizationRight P g by
      rw [← Category.assoc, henselizationLeft_comp_right, Category.assoc,
        henselizationLeft_comp_right]
      exact φ.w.symm)).choose_spec.1.2

/-- **Invariance under `ind.{w} P` base change**: for a morphism `φ : Arrow.mk f ⟶ Arrow.mk g`
in `Arrow C` whose left component lies in `ind.{w} P` and whose right component is an isomorphism,
the induced morphism `henselizationMap.{w} P φ : H_P(f) ⟶ H_P(g)` is an isomorphism. -/
lemma isIso_henselizationMap_of_ind [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [EssentiallySmall.{w} (P.Under ⊤ X)] [EssentiallySmall.{w} (P.Under ⊤ X')]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X').HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X')]
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) (hL : ind.{w} P φ.left)
    [IsIso φ.right] :
    IsIso (henselizationMap.{w} P φ) := by
  have hφ : φ.left ≫ g = f ≫ φ.right := φ.w
  obtain ⟨α, ⟨hα1, hα2⟩, -⟩ := existsUnique_lift_of_ind_of_rlp
    (rlp_henselizationRight.{w} P f) hL
    (show φ.left ≫ (g ≫ inv φ.right) = henselizationLeft P f ≫ henselizationRight P f by
      rw [henselizationLeft_comp_right, ← Category.assoc, hφ, Category.assoc,
        IsIso.hom_inv_id, comp_id])
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := existsUnique_lift_over.{w} P g α
    (henselizationRight P f ≫ φ.right)
    (P.rlp.comp_mem _ _ (rlp_henselizationRight.{w} P f) (rlp_of_isIso P φ.right))
    (by rw [← Category.assoc, hα2, Category.assoc, IsIso.inv_hom_id, comp_id])
  have hleft : henselizationMap.{w} P φ ≫ ψ = 𝟙 _ := by
    refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P f)
      (ind_henselizationLeft.{w} P f) ?_ ?_
    · rw [← Category.assoc, henselizationLeft_comp_map, Category.assoc, hψ1, hα1, comp_id]
    · apply (cancel_mono φ.right).mp
      rw [Category.assoc, Category.assoc, hψ2, henselizationMap_comp_right, id_comp]
  have hright : ψ ≫ henselizationMap.{w} P φ = 𝟙 _ := by
    have hcomp : α ≫ henselizationMap.{w} P φ = henselizationLeft P g := by
      refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P g) hL ?_ ?_
      · rw [← Category.assoc, hα1, henselizationLeft_comp_map]
      · rw [Category.assoc, henselizationMap_comp_right, ← Category.assoc, hα2, Category.assoc,
          IsIso.inv_hom_id, comp_id, henselizationLeft_comp_right]
    refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P g)
      (ind_henselizationLeft.{w} P g) ?_ ?_
    · rw [← Category.assoc, hψ1, hcomp, comp_id]
    · rw [Category.assoc, henselizationMap_comp_right, hψ2, id_comp]
  exact ⟨⟨ψ, hleft, hright⟩⟩

/-- **Preservation of morphism properties by `henselizationMap`**: if `Q : MorphismProperty C`
contains `ind.{w} P` and is stable under composition, isomorphisms, and cobase change, then for
any commutative square `φ : Arrow.mk f ⟶ Arrow.mk g` with `Q φ.left` and `[IsIso φ.right]`, the
induced morphism `henselizationMap.{w} P φ : H_P(f) ⟶ H_P(g)` also belongs to `Q`. -/
lemma henselizationMap_mem_of_mem (Q : MorphismProperty C)
    [P.HasPushouts] [P.IsMultiplicative] [P.IsStableUnderCobaseChange]
    [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P] [LocallySmall.{w} C]
    [HasPushouts C] [Q.IsStableUnderComposition] [Q.RespectsIso] [Q.IsStableUnderCobaseChange]
    (hPQ : ind.{w} P ≤ Q)
    {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [EssentiallySmall.{w} (P.Under ⊤ X)] [EssentiallySmall.{w} (P.Under ⊤ X')]
    [(MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)]
    [(MorphismProperty.Under.forget P ⊤ X').HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X')]
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g)
    [EssentiallySmall.{w} (P.Under ⊤ (pushout (henselizationLeft P f) φ.left))]
    [(MorphismProperty.Under.forget P ⊤
        (pushout (henselizationLeft P f) φ.left)).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ (pushout (henselizationLeft P f) φ.left))]
    (hL : Q φ.left) [IsIso φ.right] :
    Q (henselizationMap.{w} P φ) := by
  let D : C := pushout (henselizationLeft P f) φ.left
  let iL : henselizationObj P f ⟶ D := pushout.inl (henselizationLeft P f) φ.left
  let iR : X' ⟶ D := pushout.inr (henselizationLeft P f) φ.left
  have hiL : Q iL := Q.pushout_inl _ _ hL
  have hiR : ind.{w} P iR := (ind.{w} P).pushout_inr _ _ (ind_henselizationLeft.{w} P f)
  let fD : D ⟶ Y' := pushout.desc (henselizationRight P f ≫ φ.right) g
    (by rw [← Category.assoc, henselizationLeft_comp_right]; exact φ.w.symm)
  let ψ : CategoryTheory.Arrow.mk g ⟶ CategoryTheory.Arrow.mk fD :=
    CategoryTheory.Arrow.homMk iR (𝟙 Y') (by simp [iR, fD])
  have : IsIso ψ.right := inferInstanceAs (IsIso (𝟙 Y'))
  have : IsIso (henselizationMap.{w} P ψ) := isIso_henselizationMap_of_ind.{w} P ψ hiR
  let β : D ⟶ henselizationObj P g :=
    henselizationLeft P fD ≫ inv (henselizationMap.{w} P ψ)
  have hβ : Q β :=
    (Q.cancel_right_of_respectsIso _ _).mpr (hPQ _ (ind_henselizationLeft.{w} P fD))
  have hcomp : iL ≫ β = henselizationMap.{w} P φ := by
    refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P g)
      (ind_henselizationLeft.{w} P f) ?_ ?_
    · rw [← Category.assoc, pushout.condition, Category.assoc, henselizationLeft_comp_map]
      dsimp only [β]
      have hψ : henselizationLeft P g ≫ henselizationMap.{w} P ψ =
          iR ≫ henselizationLeft P fD := henselizationLeft_comp_map.{w} P ψ
      rw [← Category.assoc iR, ← hψ, Category.assoc, IsIso.hom_inv_id, comp_id]
    · rw [Category.assoc, henselizationMap_comp_right]
      have hψr : henselizationMap.{w} P ψ ≫ henselizationRight P fD =
          henselizationRight P g := by
        simp [ψ]
      have hβr : β ≫ henselizationRight P g = fD := by
        dsimp only [β]
        rw [Category.assoc, ← hψr, IsIso.inv_hom_id_assoc, henselizationLeft_comp_right]
      rw [hβr]
      exact pushout.inl_desc _ _ _
  rw [← hcomp]
  exact Q.comp_mem iL β hiL hβ

/-- Functorial factorization data for `(ind.{w} P, P.rlp)` on `Arrow C`. -/
noncomputable def functorialFactorizationData_ind_rlp [P.HasPushouts] [P.IsMultiplicative]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P] [PreIndSpreads.{w} P]
    [LocallySmall.{w} C] [∀ X : C, EssentiallySmall.{w} (P.Under ⊤ X)]
    [∀ X : C, (MorphismProperty.Under.forget P ⊤ X).HasPointwiseLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ X)] :
    FunctorialFactorizationData (ind.{w} P) P.rlp where
  Z :=
    { obj := fun f ↦ henselizationObj P f.hom
      map := fun φ ↦ henselizationMap.{w} P φ
      map_id := fun f ↦ by
        refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P f.hom)
          (ind_henselizationLeft.{w} P f.hom) ?_ ?_
        · simp
        · simp
      map_comp := fun {f g h} φ ψ ↦ by
        refine eq_of_comp_ind_eq_of_rlp (rlp_henselizationRight.{w} P h.hom)
          (ind_henselizationLeft.{w} P f.hom) ?_ ?_
        · simp [Category.assoc]
        · simp [Category.assoc] }
  i :=
    { app := fun f ↦ henselizationLeft P f.hom
      naturality := fun _ _ φ ↦ (henselizationLeft_comp_map.{w} P φ).symm }
  p :=
    { app := fun f ↦ henselizationRight P f.hom
      naturality := fun _ _ φ ↦ henselizationMap_comp_right.{w} P φ }
  fac := by
    ext f
    exact henselizationLeft_comp_right P f.hom
  hi f := ind_henselizationLeft.{w} P f.hom
  hp f := rlp_henselizationRight.{w} P f.hom

end KanExtension

end MorphismProperty

end CategoryTheory
