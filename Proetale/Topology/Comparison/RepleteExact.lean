/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Proetale.Replete.Abelian
import Proetale.Topology.Comparison.WeaklyContractible

/-!
# Repleteness and AB4* exactness of pro-étale abelian sheaves

The topos of pro-étale sheaves on a scheme has enough weakly contractible objects
(`Proetale.Topology.Comparison.WeaklyContractible`). Evaluating on weakly contractible
objects directly yields:

- `AlgebraicGeometry.Scheme.ProEt.hasExactLimitsOfShape_discrete`: products of abelian
  pro-étale sheaves are exact (AB4*; BS, Proposition 3.1.9; blueprint
  `prop:replete-products-exact`).
- `AlgebraicGeometry.Scheme.ProEt.isReplete`: the category of abelian pro-étale sheaves
  is replete (blueprint `prop:proet-replete`).

Exactness of sequential limits (`shortExact_limMap`) and of the Milnor telescope sequence
(`shortExact_telescope`, BS Proposition 3.1.10; blueprint `prop:lim-exact-replete`) then
follow immediately from the general theorems for replete abelian categories in
`Proetale.Replete.Abelian`.
-/

universe w w' u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.ProEt

variable {S : Scheme.{u}}

/-- Limits of shape `ℕᵒᵖ` of abelian pro-étale sheaves. Registered explicitly: typeclass
search for limit shapes in sheaf categories is prohibitively slow. -/
instance : HasLimitsOfShape ℕᵒᵖ (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  Sheaf.instHasLimitsOfShape

/-- Products indexed by a small type of abelian pro-étale sheaves, registered
explicitly. -/
instance (ι : Type w) [Small.{u + 1} ι] :
    HasLimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  hasLimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink ι)).symm

/-- Products indexed by a small type of abelian groups, registered explicitly. -/
instance (ι : Type w) [Small.{u + 1} ι] :
    HasLimitsOfShape (Discrete ι) Ab.{u + 1} :=
  hasLimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink ι)).symm

section Ab

/-- An element of a limit of abelian groups over a discrete diagram is determined by, and
can be assembled from, its components. -/
private lemma _root_.AddCommGrpCat.bijective_components_of_isLimit
    {ι : Type w} [Small.{w'} ι] {X : Discrete ι ⥤ AddCommGrpCat.{w'}} {c : Cone X}
    (hc : IsLimit c) :
    Function.Bijective (fun (t : ToType c.pt) (i : ι) ↦
      ConcreteCategory.hom (c.π.app ⟨i⟩) t) := by
  have hT : IsLimit ((CategoryTheory.forget AddCommGrpCat.{w'}).mapCone c) :=
    isLimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{w'}) hc
  have hsec : Function.Bijective
      (fun (s : (X ⋙ CategoryTheory.forget AddCommGrpCat.{w'}).sections) (i : ι) ↦ s.val ⟨i⟩) := by
    constructor
    · intro s₁ s₂ h
      apply Subtype.ext
      funext k
      exact congrFun h k.as
    · intro g
      refine ⟨⟨fun k ↦ g k.as, ?_⟩, rfl⟩
      intro k k' f
      obtain ⟨i⟩ := k
      obtain ⟨j⟩ := k'
      obtain rfl : i = j := Discrete.eq_of_hom f
      have hf : (X ⋙ CategoryTheory.forget AddCommGrpCat.{w'}).map f = 𝟙 _ :=
        Discrete.functor_map_id _ f
      rw [hf]
      exact ConcreteCategory.id_apply _
  have key : (fun (t : ToType c.pt) (i : ι) ↦ ConcreteCategory.hom (c.π.app ⟨i⟩) t) =
      (fun (s : (X ⋙ CategoryTheory.forget AddCommGrpCat.{w'}).sections) (i : ι) ↦ s.val ⟨i⟩) ∘
        (Types.isLimitEquivSections hT) := by
    funext t i
    exact (Types.isLimitEquivSections_apply hT ⟨i⟩ t).symm
  rw [key]
  exact hsec.comp (Types.isLimitEquivSections hT).bijective

end Ab

section Sheaf

/-- The sections functor of abelian pro-étale sheaves over (the image in the pro-étale
site of) an object of the affine pro-étale site. -/
private def secW (W : S.AffineProEt) :
    Sheaf (ProEt.topology S) Ab.{u + 1} ⥤ Ab.{u + 1} :=
  sheafToPresheaf _ _ ⋙
    (CategoryTheory.evaluation (S.ProEt)ᵒᵖ Ab.{u + 1}).obj
      (op ((AffineProEt.toProEt S).obj W))

/-- The sections functor preserves all limits that exist in `Ab`: the forgetful functor
to presheaves creates them and evaluation preserves them. -/
private instance (W : S.AffineProEt) {J : Type w} [Category.{w'} J]
    [HasLimitsOfShape J Ab.{u + 1}] : PreservesLimitsOfShape J (secW W) :=
  inferInstanceAs (PreservesLimitsOfShape J (_ ⋙ _))

/-- Products of epimorphisms of abelian pro-étale sheaves are epimorphisms
(BS, Proposition 3.1.9; the topos of pro-étale sheaves satisfies AB4*). -/
theorem epi_piMap {ι : Type w} [Small.{u + 1} ι]
    (A B : ι → Sheaf (ProEt.topology S) Ab.{u + 1}) (φ : ∀ i, A i ⟶ B i)
    [∀ i, Epi (φ i)] : Epi (Limits.Pi.map φ) := by
  refine AffineProEt.epi_of_forall_surjective_app _ fun W hW ↦ ?_
  have hA : IsLimit ((secW W).mapCone (limit.cone (Discrete.functor A))) :=
    isLimitOfPreserves (secW W) (limit.isLimit (Discrete.functor A))
  have hB : IsLimit ((secW W).mapCone (limit.cone (Discrete.functor B))) :=
    isLimitOfPreserves (secW W) (limit.isLimit (Discrete.functor B))
  have hbijA := AddCommGrpCat.bijective_components_of_isLimit hA
  have hbijB := AddCommGrpCat.bijective_components_of_isLimit hB
  intro t
  have hsec : ∀ i, ∃ u, ConcreteCategory.hom
      ((φ i).hom.app (op ((AffineProEt.toProEt S).obj W))) u =
      ConcreteCategory.hom ((secW W).map (Pi.π B i)) t :=
    fun i ↦ AffineProEt.surjective_app_of_epi (φ i) hW _
  choose u hu using hsec
  obtain ⟨s, hs⟩ := hbijA.2 u
  have hsi : ∀ i, ConcreteCategory.hom ((secW W).map (Pi.π A i)) s = u i :=
    fun i ↦ congrFun hs i
  refine ⟨s, hbijB.1 ?_⟩
  funext i
  have e1 : (secW W).map (Limits.Pi.map φ) ≫ (secW W).map (Pi.π B i) =
      (secW W).map (Pi.π A i) ≫ (secW W).map (φ i) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Limits.Pi.map_π]
  calc ConcreteCategory.hom ((secW W).map (Pi.π B i))
        (ConcreteCategory.hom ((secW W).map (Limits.Pi.map φ)) s)
      = ConcreteCategory.hom ((secW W).map (Limits.Pi.map φ) ≫ (secW W).map (Pi.π B i))
          s := (ConcreteCategory.comp_apply _ _ _).symm
    _ = ConcreteCategory.hom ((secW W).map (Pi.π A i) ≫ (secW W).map (φ i)) s :=
        ConcreteCategory.congr_hom e1 s
    _ = ConcreteCategory.hom ((secW W).map (φ i))
          (ConcreteCategory.hom ((secW W).map (Pi.π A i)) s) :=
        ConcreteCategory.comp_apply _ _ _
    _ = ConcreteCategory.hom ((secW W).map (φ i)) (u i) := by rw [hsi i]
    _ = ConcreteCategory.hom ((secW W).map (Pi.π B i)) t := hu i

/-- Products of abelian pro-étale sheaves preserve epimorphisms. -/
instance preservesEpimorphisms_lim_discrete (ι : Type w) [Small.{u + 1} ι] :
    Functor.PreservesEpimorphisms
      (lim (J := Discrete ι) (C := Sheaf (ProEt.topology S) Ab.{u + 1})) where
  preserves {F G} α _ := by
    let eF : F ≅ Discrete.functor (fun i ↦ F.obj ⟨i⟩) := Discrete.natIso fun _ ↦ Iso.refl _
    let eG : G ≅ Discrete.functor (fun i ↦ G.obj ⟨i⟩) := Discrete.natIso fun _ ↦ Iso.refl _
    have heq : lim.map α = (HasLimit.isoOfNatIso eF).hom ≫
        Limits.Pi.map (fun i ↦ α.app ⟨i⟩) ≫ (HasLimit.isoOfNatIso eG).inv := by
      refine limit.hom_ext fun ⟨i⟩ ↦ ?_
      simp [eF, eG]
    rw [heq]
    have (i : ι) : Epi (α.app ⟨i⟩) := inferInstance
    have : Epi (Limits.Pi.map (fun i ↦ α.app ⟨i⟩)) := epi_piMap _ _ _
    exact epi_comp _ _

/-- Products of abelian pro-étale sheaves are exact (AB4*). -/
instance hasExactLimitsOfShape_discrete (ι : Type w) [Small.{u + 1} ι] :
    HasExactLimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  hasExactLimitsOfShape_of_preservesEpi _ _

/-- The category of abelian pro-étale sheaves is replete: projections from sequential limits
of epimorphic transition maps are epimorphisms. -/
instance isReplete : IsReplete (Sheaf (ProEt.topology S) Ab.{u + 1}) where
  epi_pi_app_of_forall_epi_map F hF c hc n := by
    refine AffineProEt.epi_of_forall_surjective_app _ fun W hW ↦ ?_
    have hL : IsLimit ((secW W ⋙ CategoryTheory.forget Ab.{u + 1}).mapCone c) :=
      isLimitOfPreserves (CategoryTheory.forget Ab.{u + 1}) (isLimitOfPreserves (secW W) hc)
    have hstep : ∀ k : ℕ, Function.Surjective
        (ConcreteCategory.hom ((secW W).map (F.map (homOfLE k.le_succ).op))) := fun k ↦ by
      have := hF k
      exact AffineProEt.surjective_app_of_epi _ hW
    intro x₀
    let xAbove : ∀ d : ℕ, ToType ((secW W).obj (F.obj (op (n + d)))) :=
      Nat.rec x₀ fun d x ↦ (hstep (n + d) x).choose
    have hxAbove : ∀ d : ℕ, ConcreteCategory.hom
        ((secW W).map (F.map (homOfLE (n + d).le_succ).op)) (xAbove (d + 1)) = xAbove d :=
      fun d ↦ (hstep (n + d) (xAbove d)).choose_spec
    let x : ∀ k : ℕ, ToType ((secW W).obj (F.obj (op k))) := fun k ↦
      if hk : k ≤ n then
        ConcreteCategory.hom ((secW W).map (F.map (homOfLE hk).op)) x₀
      else
        cast (congrArg (fun m ↦ ToType ((secW W).obj (F.obj (op m))))
          (Nat.add_sub_of_le (Nat.le_of_not_ge hk))) (xAbove (k - n))
    have hx_step : ∀ k : ℕ, ConcreteCategory.hom
        ((secW W).map (F.map (homOfLE k.le_succ).op)) (x (k + 1)) = x k := by
      intro k
      by_cases hkn : k + 1 ≤ n
      · have hk : k ≤ n := Nat.le_of_succ_le hkn
        simp only [x, dite_eq_left hkn, dite_eq_left hk]
        have hcomp : F.map (homOfLE hkn).op ≫ F.map (homOfLE k.le_succ).op =
            F.map (homOfLE hk).op := by rw [← F.map_comp]; rfl
        rw [← ConcreteCategory.comp_apply, ← (secW W).map_comp, hcomp]
      · by_cases hk : k ≤ n
        · have hkeq : k = n := by omega
          subst hkeq
          simp only [x, dite_eq_right hkn, dite_eq_left le_rfl]
          have h0 : (secW W).map (F.map (homOfLE (le_refl k)).op) = 𝟙 _ := by
            change (secW W).map (F.map (𝟙 (op k))) = 𝟙 _
            rw [F.map_id, (secW W).map_id]
          rw [h0, ConcreteCategory.id_apply]
          have hcast : ∀ (b : ℕ) (hb : k + b = k + 1), b = 1 →
              cast (congrArg (fun m ↦ ToType ((secW W).obj (F.obj (op m)))) hb) (xAbove b) =
                xAbove 1 := by
            rintro _ _ rfl; rfl
          rw [hcast (k + 1 - k) (by omega) (by omega)]
          exact hxAbove 0
        · simp only [x, dite_eq_right hkn, dite_eq_right hk]
          have hsub : k + 1 - n = (k - n) + 1 := by omega
          have : ∀ (a b : ℕ) (ha : n + a = k) (hb : n + b = k + 1) (hab : b = a + 1),
              ConcreteCategory.hom ((secW W).map (F.map (homOfLE k.le_succ).op))
                (cast (congrArg (fun m ↦ ToType ((secW W).obj (F.obj (op m)))) hb) (xAbove b)) =
              cast (congrArg (fun m ↦ ToType ((secW W).obj (F.obj (op m)))) ha) (xAbove a) := by
            rintro a _ rfl hb rfl
            exact hxAbove a
          exact this (k - n) (k + 1 - n) (by omega) (by omega) hsub
    have hx_all : ∀ (m k : ℕ) (h : m ≤ k),
        ConcreteCategory.hom ((secW W).map (F.map (homOfLE h).op)) (x k) = x m := by
      intro m k h
      induction k, h using Nat.le_induction with
      | base =>
        change ConcreteCategory.hom ((secW W).map (F.map (𝟙 (op m)))) (x m) = x m
        rw [F.map_id, (secW W).map_id, ConcreteCategory.id_apply]
      | succ k hmk ih =>
        have hcomp : F.map (homOfLE (Nat.le_trans hmk k.le_succ)).op =
            F.map (homOfLE k.le_succ).op ≫ F.map (homOfLE hmk).op := by
          rw [← F.map_comp]; rfl
        rw [hcomp, (secW W).map_comp, ConcreteCategory.comp_apply, hx_step k, ih]
    refine ⟨(Types.isLimitEquivSections hL).symm
      ⟨fun k ↦ x k.unop, fun {k k'} f ↦ hx_all k'.unop k.unop (leOfHom f.unop)⟩, ?_⟩
    have hπ := Types.isLimitEquivSections_symm_apply hL
      ⟨fun k ↦ x k.unop, fun {k k'} f ↦ hx_all k'.unop k.unop (leOfHom f.unop)⟩ (op n)
    have hx_n : x n = x₀ := by
      simp only [x, dite_eq_left le_rfl]
      change ConcreteCategory.hom ((secW W).map (F.map (𝟙 (op n)))) x₀ = x₀
      rw [F.map_id, (secW W).map_id, ConcreteCategory.id_apply]
    exact hπ.trans hx_n

/-- **Mittag-Leffler for pro-étale abelian sheaves** (BS, Proposition 3.1.10; blueprint
`prop:lim-exact-replete`): the limit of a levelwise short exact sequence of inverse
systems of abelian pro-étale sheaves is short exact whenever the first system has
epimorphic transition maps. -/
theorem shortExact_limMap {T : ShortComplex (ℕᵒᵖ ⥤ Sheaf (ProEt.topology S) Ab.{u + 1})}
    (hTk : ∀ k : ℕᵒᵖ, (T.map ((CategoryTheory.evaluation ℕᵒᵖ
      (Sheaf (ProEt.topology S) Ab.{u + 1})).obj k)).ShortExact)
    (hX₁ : ∀ n : ℕ, Epi (SequentialSystem.transition T.X₁ n)) :
    (T.map lim).ShortExact :=
  IsReplete.shortExact_limMap hTk hX₁

/-- **The Milnor sequence for pro-étale abelian sheaves** (BS, Proposition 3.1.10):
if `G` has epimorphic transition maps, the sequence `0 → lim G → ∏ Gₙ → ∏ Gₙ → 0`
is short exact. -/
theorem shortExact_telescope (G : ℕᵒᵖ ⥤ Sheaf (ProEt.topology S) Ab.{u + 1})
    (hG : ∀ n, Epi (SequentialSystem.transition G n)) :
    (ShortComplex.mk (SequentialSystem.limToPi G) (SequentialSystem.telescope G)
      (SequentialSystem.limToPi_comp_telescope G)).ShortExact :=
  IsReplete.shortExact_telescope G hG

end Sheaf

end AlgebraicGeometry.Scheme.ProEt
