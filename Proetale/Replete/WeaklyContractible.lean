/-
Copyright (c) 2025 Jiedong Jiang, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Types.Basic
import Proetale.Replete.Basic

/-!
# Weakly contractible objects, repleteness, and AB4*

In a (pre)topos, a weakly contractible object is an object `F` such that every epimorphism
`p : G ⟶ F` splits. In a (pre)topos or abelian category, this is equivalent to being a
projective object.

We prove the general categorical consequences of having enough projectives:

- `CategoryTheory.EnoughProjectives.isReplete`: any category with enough projectives is
  replete (Bhatt–Scholze, Proposition 3.2.3; blueprint `prop:wc-replete`).
- `CategoryTheory.EnoughProjectives.epi_piMap`,
  `CategoryTheory.EnoughProjectives.preservesEpimorphisms_lim_discrete`, and
  `CategoryTheory.EnoughProjectives.hasExactLimitsOfShape_discrete`: products of epimorphisms
  are epimorphisms, so any abelian category with enough projectives satisfies AB4*.
-/

universe w v u

namespace CategoryTheory

open Limits Opposite

variable {C : Type u} [Category.{v} C]

instance {X P : C} [Projective P] (f : X ⟶ P) [Epi f] : IsSplitEpi f :=
  ⟨⟨⟨Projective.factorThru (𝟙 P) f, by simp⟩⟩⟩

/-- If `C` has pullbacks and epimorphisms are stable under pullbacks, `P` is projective
if and only if every epimorphism to `P` splits.
The conditions hold for example in abelian categories and pretopoi. -/
lemma Projective.iff_forall_isSplitEpi_of_hasPullbacks [HasPullbacks C]
    (H : ∀ {X E S : C} (f : X ⟶ S) (e : E ⟶ S), Epi e → Epi (pullback.fst f e)) (P : C) :
    Projective P ↔ ∀ {X : C} (f : X ⟶ P), Epi f → IsSplitEpi f := by
  refine ⟨fun hP X f hf ↦ inferInstance, fun h ↦ ⟨fun {E X} f e he ↦ ?_⟩⟩
  obtain ⟨a, ha⟩ := h (pullback.fst f e) (H f e he)
  use a ≫ pullback.snd f e
  simp [← pullback.condition, reassoc_of% ha]

/-- An object `P` is weakly contractible if it is projective. -/
class abbrev WeaklyContractible (P : C) := Projective P

/-- If `C` has enough projectives, being an epimorphism can be detected on sections over
projective objects. -/
lemma EnoughProjectives.epi_iff_forall_projective [EnoughProjectives C] {X Y : C} (f : X ⟶ Y) :
    Epi f ↔ ∀ (P : C), Projective P → Function.Surjective ((coyoneda.obj (op P)).map f) := by
  refine ⟨fun hf P hP ↦ ?_, fun H ↦ ?_⟩
  · exact (epi_iff_surjective _).mp <|
      (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj P).mp hP |>.preserves f
  · obtain ⟨(g : Projective.over Y ⟶ X), (hg : g ≫ f = _)⟩ :=
      H (Projective.over Y) inferInstance (Projective.π Y)
    exact epi_of_epi_fac hg

/-- Any category with enough projectives is replete: projections from sequential limits of
epimorphic transition maps are epimorphisms (blueprint `prop:wc-replete`). -/
instance (priority := 100) EnoughProjectives.isReplete [EnoughProjectives C] : IsReplete C where
  epi_pi_app_of_forall_epi_map F hF c hc n := by
    rw [EnoughProjectives.epi_iff_forall_projective]
    intro P hP f₀
    -- Build compatible morphisms `P ⟶ F (op k)` inductively for `k ≥ n` using projectivity
    -- of `P` and epimorphicity of the transition maps, and by composition for `k ≤ n`.
    let gAbove : ∀ d : ℕ, P ⟶ F.obj (op (n + d)) :=
      Nat.rec f₀ fun d g ↦
        haveI := hF (n + d)
        Projective.factorThru g (F.map (homOfLE (n + d).le_succ).op)
    have hgAbove : ∀ d : ℕ,
        gAbove (d + 1) ≫ F.map (homOfLE (n + d).le_succ).op = gAbove d := fun d ↦ by
      have := hF (n + d)
      exact Projective.factorThru_comp (gAbove d) (F.map (homOfLE (n + d).le_succ).op)
    let g : ∀ k : ℕ, P ⟶ F.obj (op k) := fun k ↦
      if hk : k ≤ n then
        f₀ ≫ F.map (homOfLE hk).op
      else
        gAbove (k - n) ≫ eqToHom (congrArg (fun m ↦ F.obj (op m))
          (Nat.add_sub_of_le (Nat.le_of_not_ge hk)))
    have hg_step : ∀ k : ℕ, g (k + 1) ≫ F.map (homOfLE k.le_succ).op = g k := by
      intro k
      by_cases hkn : k + 1 ≤ n
      · have hk : k ≤ n := Nat.le_of_succ_le hkn
        simp only [g, dite_eq_left hkn, dite_eq_left hk, Category.assoc, ← F.map_comp]
        rfl
      · by_cases hk : k ≤ n
        · have hkeq : k = n := by omega
          subst hkeq
          simp only [g, dite_eq_right hkn, dite_eq_left le_rfl]
          have hid : F.map (homOfLE (le_refl k)).op = 𝟙 _ := F.map_id (op k)
          rw [hid, Category.comp_id]
          have hsub : k + 1 - k = 1 := by omega
          have hstep : ∀ (b : ℕ) (hb : k + b = k + 1), b = 1 →
              gAbove b ≫ eqToHom (congrArg (fun m ↦ F.obj (op m)) hb) ≫
                F.map (homOfLE k.le_succ).op = f₀ := by
            rintro _ _ rfl
            simp [gAbove]
          rw [Category.assoc]
          exact hstep (k + 1 - k) (by omega) hsub
        · simp only [g, dite_eq_right hkn, dite_eq_right hk]
          have hstep : ∀ (a b : ℕ) (ha : n + a = k) (hb : n + b = k + 1), b = a + 1 →
              gAbove b ≫ eqToHom (congrArg (fun m ↦ F.obj (op m)) hb) ≫
                F.map (homOfLE k.le_succ).op =
              gAbove a ≫ eqToHom (congrArg (fun m ↦ F.obj (op m)) ha) := by
            rintro a _ rfl hb rfl
            simpa using hgAbove a
          rw [Category.assoc]
          exact hstep (k - n) (k + 1 - n) (by omega) (by omega) (by omega)
    have hg_all : ∀ (m k : ℕ) (h : m ≤ k), g k ≫ F.map (homOfLE h).op = g m := by
      intro m k h
      induction k, h using Nat.le_induction with
      | base => exact (congrArg (g m ≫ ·) (F.map_id (op m))).trans (Category.comp_id _)
      | succ k hmk ih =>
        have hcomp : F.map (homOfLE (Nat.le_trans hmk k.le_succ)).op =
            F.map (homOfLE k.le_succ).op ≫ F.map (homOfLE hmk).op := by
          rw [← F.map_comp]; rfl
        rw [hcomp, ← Category.assoc, hg_step k, ih]
    let s : Cone F :=
      { pt := P
        π :=
          { app := fun k ↦ g k.unop
            naturality := fun {k k'} α ↦ by
              dsimp
              rw [Category.id_comp]
              exact (hg_all k'.unop k.unop (leOfHom α.unop)).symm } }
    refine ⟨hc.lift s, ?_⟩
    change hc.lift s ≫ c.π.app (op n) = f₀
    rw [hc.fac s (op n)]
    dsimp [s, g]
    rw [dite_eq_left le_rfl]
    exact (congrArg (f₀ ≫ ·) (F.map_id (op n))).trans (Category.comp_id _)

/-- Products of epimorphisms in any category with enough projectives are epimorphisms. -/
theorem EnoughProjectives.epi_piMap [EnoughProjectives C] {ι : Type w}
    (A B : ι → C) [HasProduct A] [HasProduct B]
    (φ : ∀ i, A i ⟶ B i) [∀ i, Epi (φ i)] : Epi (Limits.Pi.map φ) := by
  rw [EnoughProjectives.epi_iff_forall_projective]
  intro P hP f
  refine ⟨Pi.lift fun i ↦ Projective.factorThru (f ≫ Pi.π B i) (φ i), ?_⟩
  apply Pi.hom_ext
  intro i
  dsimp [coyoneda]
  rw [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc, Projective.factorThru_comp]

/-- Products in any category with enough projectives preserve epimorphisms. -/
lemma EnoughProjectives.preservesEpimorphisms_lim_discrete [EnoughProjectives C] (ι : Type w)
    [HasLimitsOfShape (Discrete ι) C] :
    Functor.PreservesEpimorphisms (lim (J := Discrete ι) (C := C)) where
  preserves {F G} α _ := by
    let eF : F ≅ Discrete.functor (fun i ↦ F.obj ⟨i⟩) := Discrete.natIso fun _ ↦ Iso.refl _
    let eG : G ≅ Discrete.functor (fun i ↦ G.obj ⟨i⟩) := Discrete.natIso fun _ ↦ Iso.refl _
    have heq : lim.map α = (HasLimit.isoOfNatIso eF).hom ≫
        Limits.Pi.map (fun i ↦ α.app ⟨i⟩) ≫ (HasLimit.isoOfNatIso eG).inv := by
      refine limit.hom_ext fun ⟨i⟩ ↦ ?_
      simp [eF, eG]
    rw [heq]
    have hE : ∀ i : ι, Epi (α.app ⟨i⟩) := fun i ↦ by
      classical
      refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
      let H : Discrete ι ⥤ C := Discrete.functor fun j ↦ if j = i then Z else G.obj ⟨j⟩
      let β₁ : G ⟶ H := Discrete.natTrans fun ⟨j⟩ ↦
        if h : j = i then eqToHom (by subst h; rfl) ≫ g₁ ≫ eqToHom (by simp [H, h])
        else eqToHom (by simp [H, h])
      let β₂ : G ⟶ H := Discrete.natTrans fun ⟨j⟩ ↦
        if h : j = i then eqToHom (by subst h; rfl) ≫ g₂ ≫ eqToHom (by simp [H, h])
        else eqToHom (by simp [H, h])
      have hα : α ≫ β₁ = α ≫ β₂ := by
        ext ⟨j⟩
        dsimp [β₁, β₂]
        split_ifs with h
        · subst h
          simpa using hg =≫ eqToHom (by simp [H] : Z = H.obj ⟨j⟩)
        · rfl
      have hβ := (cancel_epi α).mp hα
      have hi := congrArg (fun nt : G ⟶ H ↦ nt.app ⟨i⟩) hβ
      dsimp [β₁, β₂] at hi
      simp only [↓reduceDIte, Category.id_comp, cancel_mono] at hi
      exact hi
    have : Epi (Limits.Pi.map (fun i ↦ α.app ⟨i⟩)) := EnoughProjectives.epi_piMap _ _ _
    exact epi_comp _ _

/-- Any abelian category with enough projectives satisfies AB4*: products are exact. -/
lemma EnoughProjectives.hasExactLimitsOfShape_discrete [Abelian C] [EnoughProjectives C]
    (ι : Type w) [HasLimitsOfShape (Discrete ι) C] :
    HasExactLimitsOfShape (Discrete ι) C :=
  haveI := EnoughProjectives.preservesEpimorphisms_lim_discrete (C := C) ι
  hasExactLimitsOfShape_of_preservesEpi _ _

end CategoryTheory
