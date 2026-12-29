/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.Product
import Proetale.Mathlib.CategoryTheory.Abelian.SequentialSystem
import Proetale.Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Category.Grp.Limits

/-!
# Mittag-Leffler diagram chases and levelwise `Ext`-systems

Let `A` be an abelian category with `HasExt.{w} A`, and let `Z : A`. For an inverse
system `F : ℕᵒᵖ ⥤ A` we define the inverse system `levelSystem Z F i` of levelwise
`Ext`-groups `n ↦ Ext Z (F.obj (op n)) i`, together with:

- Elementwise Mittag-Leffler criteria (`isMittagLeffler_forget_iff`,
  `isMittagLeffler_forget_of_finite`, `isMittagLeffler_forget_of_app_bijective`,
  `isMittagLeffler_of_exact`, `surjective_limMap_and_exact`).
- The levelwise connecting homomorphism `levelDelta` and its exactness/vanishing
  properties, used by `Proetale/Replete/ExtLimit.lean` to prove the canonical
  Mittag-Leffler `Ext`-limit comparison (`Ext.bijective_extLimitToLimit_of_isMittagLeffler`).
-/

universe w t v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Abelian.Ext

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [HasExt.{w} (ℕᵒᵖ ⥤ A)]

/-- Limits of `ℕᵒᵖ`-shaped diagrams of abelian groups, registered explicitly. -/
instance : HasLimitsOfShape ℕᵒᵖ AddCommGrpCat.{w} := inferInstance

section LevelSystem

variable (Z : A) (F : ℕᵒᵖ ⥤ A)

/-- The inverse system of levelwise `Ext`-groups `n ↦ Ext Z (F.obj (op n)) i`. -/
noncomputable def levelSystem (i : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{w} :=
  F ⋙ extFunctorObj Z i

variable {Z F} in
omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] in
lemma levelSystem_map_apply (i : ℕ) {k k' : ℕᵒᵖ} (f : k ⟶ k') (x : Ext Z (F.obj k) i) :
    ConcreteCategory.hom ((levelSystem Z F i).map f) x = x.comp (Ext.mk₀ (F.map f)) (add_zero i) :=
  rfl

end LevelSystem

section AbChase

/-! ### Two Mittag-Leffler-type diagram chases for systems of abelian groups -/

variable {B C D : ℕᵒᵖ ⥤ AddCommGrpCat.{w}} (g : B ⟶ C) (h : C ⟶ D)

/-- A family of elements of an `ℕᵒᵖ`-indexed system of abelian groups which is
compatible with the successive transition maps assembles into an element of the limit
with the given components. -/
private lemma exists_limit_elem {F : ℕᵒᵖ ⥤ AddCommGrpCat.{w}}
    (x : ∀ n : ℕ, ToType (F.obj (op n)))
    (hx : ∀ n, ConcreteCategory.hom (SequentialSystem.transition F n) (x (n + 1)) = x n) :
    ∃ t : ToType ((limit F : AddCommGrpCat.{w})), ∀ k : ℕᵒᵖ,
      ConcreteCategory.hom (limit.π F k) t = x k.unop := by
  have hxall : ∀ (m n : ℕ) (hmn : m ≤ n),
      ConcreteCategory.hom (F.map (homOfLE hmn).op) (x n) = x m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      have h1 : (homOfLE (le_refl m)).op = 𝟙 (op m) := rfl
      calc ConcreteCategory.hom (F.map (homOfLE (le_refl m)).op) (x m)
          = ConcreteCategory.hom (F.map (𝟙 (op m))) (x m) := by rw [h1]
        _ = ConcreteCategory.hom (𝟙 (F.obj (op m))) (x m) := by rw [F.map_id]
        _ = x m := ConcreteCategory.id_apply _
    | succ n hmn ih =>
      have hsplit : (homOfLE (le_trans hmn (Nat.le_succ n))).op =
          (homOfLE (Nat.le_succ n)).op ≫ (homOfLE hmn).op := rfl
      calc ConcreteCategory.hom (F.map (homOfLE (le_trans hmn (Nat.le_succ n))).op)
            (x (n + 1))
          = ConcreteCategory.hom
              (F.map ((homOfLE (Nat.le_succ n)).op ≫ (homOfLE hmn).op)) (x (n + 1)) := by
            rw [hsplit]
        _ = ConcreteCategory.hom
              (F.map (homOfLE (Nat.le_succ n)).op ≫ F.map (homOfLE hmn).op)
              (x (n + 1)) := by
            rw [Functor.map_comp]
        _ = ConcreteCategory.hom (F.map (homOfLE hmn).op)
              (ConcreteCategory.hom (SequentialSystem.transition F n) (x (n + 1))) :=
            ConcreteCategory.comp_apply _ _ _
        _ = ConcreteCategory.hom (F.map (homOfLE hmn).op) (x n) := by rw [hx n]
        _ = x m := ih
  have hLF : IsLimit ((CategoryTheory.forget AddCommGrpCat.{w}).mapCone
      (limit.cone F)) :=
    isLimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{w}) (limit.isLimit F)
  have hmemsec : (fun k : ℕᵒᵖ ↦ x k.unop) ∈
      (F ⋙ CategoryTheory.forget AddCommGrpCat.{w}).sections := by
    intro k k' f
    exact hxall k'.unop k.unop (leOfHom f.unop)
  exact ⟨(Types.isLimitEquivSections hLF).symm ⟨fun k ↦ x k.unop, hmemsec⟩,
    fun k ↦ Types.isLimitEquivSections_symm_apply hLF _ k⟩

/-- The components of an element of the limit are compatible with the successive
transition maps. -/
private lemma transition_π_apply {F : ℕᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ToType ((limit F : AddCommGrpCat.{w}))) (n : ℕ) :
    ConcreteCategory.hom (SequentialSystem.transition F n)
      (ConcreteCategory.hom (limit.π F (op (n + 1))) t) =
      ConcreteCategory.hom (limit.π F (op n)) t :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom (limit.w F (homOfLE (Nat.le_succ n)).op) t)

/-- To identify the image of an element under `limMap`, it suffices to identify all of
its components. -/
private lemma limMap_apply_eq {F G : ℕᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G)
    (s : ToType ((limit F : AddCommGrpCat.{w})))
    (t : ToType ((limit G : AddCommGrpCat.{w})))
    (hst : ∀ k : ℕᵒᵖ, ConcreteCategory.hom (τ.app k)
      (ConcreteCategory.hom (limit.π F k) s) = ConcreteCategory.hom (limit.π G k) t) :
    ConcreteCategory.hom (limMap τ) s = t := by
  refine Concrete.limit_ext _ _ _ fun k ↦ ?_
  calc ConcreteCategory.hom (limit.π G k) (ConcreteCategory.hom (limMap τ) s)
      = ConcreteCategory.hom (limMap τ ≫ limit.π G k) s :=
        (ConcreteCategory.comp_apply _ _ _).symm
    _ = ConcreteCategory.hom (limit.π F k ≫ τ.app k) s :=
        ConcreteCategory.congr_hom (limMap_π τ k) s
    _ = ConcreteCategory.hom (τ.app k) (ConcreteCategory.hom (limit.π F k) s) :=
        ConcreteCategory.comp_apply _ _ _
    _ = ConcreteCategory.hom (limit.π G k) t := hst k

/-! #### The Mittag-Leffler condition for systems of abelian groups -/

/-- If the successive transition maps of a system of abelian groups are surjective,
then so are all the maps `F.obj (op n) ⟶ F.obj (op m)` for `m ≤ n`. -/
lemma surjective_map_of_surjective_transition {F : ℕᵒᵖ ⥤ AddCommGrpCat.{w}}
    (hF : ∀ n, Function.Surjective
      (ConcreteCategory.hom (SequentialSystem.transition F n)))
    {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (ConcreteCategory.hom (F.map (homOfLE hmn).op)) := by
  have hepi : ∀ n', Epi (SequentialSystem.transition F n') := fun n' ↦
    (AddCommGrpCat.epi_iff_surjective _).mpr (hF n')
  exact (AddCommGrpCat.epi_iff_surjective _).mp
    (SequentialSystem.epi_map_of_epi_transition F hepi hmn)

/-- The Mittag-Leffler condition for an `ℕᵒᵖ`-indexed system of abelian groups,
elementwise: for every level `n` there is an `m ≥ n` such that the image of any
element of level `m` in level `n` is also in the image of every level `k ≥ n`. -/
lemma isMittagLeffler_forget_iff (C : ℕᵒᵖ ⥤ AddCommGrpCat.{w}) :
    (C ⋙ CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler ↔
      ∀ n : ℕ, ∃ (m : ℕ) (hm : n ≤ m), ∀ (k : ℕ) (hk : n ≤ k),
        ∀ x : ToType (C.obj (op m)), ∃ y : ToType (C.obj (op k)),
          ConcreteCategory.hom (C.map (homOfLE hk).op) y =
            ConcreteCategory.hom (C.map (homOfLE hm).op) x := by
  rw [Functor.isMittagLeffler_nat_iff]
  refine forall_congr' fun n ↦ exists_congr fun m ↦ exists_congr fun hm ↦
    forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  constructor
  · intro hsub x
    obtain ⟨y, hy⟩ := hsub (Set.mem_range_self x)
    exact ⟨y, hy⟩
  · rintro hx _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx x
    exact ⟨y, hy⟩

/-- A system of finite abelian groups satisfies the Mittag-Leffler condition. -/
lemma isMittagLeffler_forget_of_finite (C : ℕᵒᵖ ⥤ AddCommGrpCat.{w})
    (hC : ∀ n : ℕ, Finite (ToType (C.obj (op n)))) :
    (C ⋙ CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler :=
  haveI : ∀ j : ℕᵒᵖ, Finite ((C ⋙ CategoryTheory.forget AddCommGrpCat.{w}).obj j) :=
    fun j ↦ hC j.unop
  Functor.isMittagLeffler_of_finite _

/-- The Mittag-Leffler condition descends along a levelwise bijective morphism of
systems of abelian groups. -/
lemma isMittagLeffler_forget_of_app_bijective {C D : ℕᵒᵖ ⥤ AddCommGrpCat.{w}}
    (φ : C ⟶ D) (hφ : ∀ k, Function.Bijective (ConcreteCategory.hom (φ.app k)))
    (hD : (D ⋙ CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler) :
    (C ⋙ CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler :=
  Functor.IsMittagLeffler.of_natTrans_bijective
    (Functor.whiskerRight φ (CategoryTheory.forget AddCommGrpCat.{w})) hφ hD

/-- **Mittag-Leffler for a quotient-like term.** Suppose `B ⟶ C ⟶ D` are maps of
inverse systems of abelian groups which are levelwise exact at `C` (`range g = ker h`),
`h` is levelwise surjective, the transition maps of `B` are surjective, and `D`
satisfies the Mittag-Leffler condition. Then `C` satisfies the Mittag-Leffler
condition. -/
lemma isMittagLeffler_of_exact
    (hexact : ∀ (k : ℕᵒᵖ) (c : C.obj k), ConcreteCategory.hom (h.app k) c = 0 →
      ∃ b : B.obj k, ConcreteCategory.hom (g.app k) b = c)
    (hsurj : ∀ k, Function.Surjective (ConcreteCategory.hom (h.app k)))
    (hB : ∀ n, Function.Surjective
      (ConcreteCategory.hom (SequentialSystem.transition B n)))
    (hD : (D ⋙ CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler) :
    (C ⋙ CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler := by
  rw [isMittagLeffler_forget_iff] at hD ⊢
  intro n
  obtain ⟨m, hm, hstab⟩ := hD n
  refine ⟨m, hm, fun k hk c ↦ ?_⟩
  obtain ⟨d', hd'⟩ := hstab k hk (ConcreteCategory.hom (h.app (op m)) c)
  obtain ⟨c', hc'⟩ := hsurj (op k) d'
  have hnat1 : ConcreteCategory.hom (h.app (op n))
      (ConcreteCategory.hom (C.map (homOfLE hk).op) c') =
      ConcreteCategory.hom (D.map (homOfLE hk).op) d' := by
    calc ConcreteCategory.hom (h.app (op n))
          (ConcreteCategory.hom (C.map (homOfLE hk).op) c')
        = ConcreteCategory.hom (C.map (homOfLE hk).op ≫ h.app (op n)) c' :=
          (ConcreteCategory.comp_apply _ _ _).symm
      _ = ConcreteCategory.hom (h.app (op k) ≫ D.map (homOfLE hk).op) c' :=
          ConcreteCategory.congr_hom (h.naturality (homOfLE hk).op) c'
      _ = ConcreteCategory.hom (D.map (homOfLE hk).op)
            (ConcreteCategory.hom (h.app (op k)) c') :=
          ConcreteCategory.comp_apply _ _ _
      _ = ConcreteCategory.hom (D.map (homOfLE hk).op) d' := by rw [hc']
  have hnat2 : ConcreteCategory.hom (h.app (op n))
      (ConcreteCategory.hom (C.map (homOfLE hm).op) c) =
      ConcreteCategory.hom (D.map (homOfLE hm).op)
        (ConcreteCategory.hom (h.app (op m)) c) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom (h.naturality (homOfLE hm).op) c).trans
        (ConcreteCategory.comp_apply _ _ _))
  have hzero : ConcreteCategory.hom (h.app (op n))
      (ConcreteCategory.hom (C.map (homOfLE hk).op) c' -
        ConcreteCategory.hom (C.map (homOfLE hm).op) c) = 0 := by
    rw [map_sub, hnat1, hnat2, hd', sub_self]
  obtain ⟨b, hb⟩ := hexact (op n) _ hzero
  obtain ⟨b', hb'⟩ := surjective_map_of_surjective_transition hB hk b
  refine ⟨c' - ConcreteCategory.hom (g.app (op k)) b', ?_⟩
  have hgnat : ConcreteCategory.hom (C.map (homOfLE hk).op)
      (ConcreteCategory.hom (g.app (op k)) b') =
      ConcreteCategory.hom (C.map (homOfLE hk).op) c' -
        ConcreteCategory.hom (C.map (homOfLE hm).op) c := by
    calc ConcreteCategory.hom (C.map (homOfLE hk).op)
          (ConcreteCategory.hom (g.app (op k)) b')
        = ConcreteCategory.hom (g.app (op k) ≫ C.map (homOfLE hk).op) b' :=
          (ConcreteCategory.comp_apply _ _ _).symm
      _ = ConcreteCategory.hom (B.map (homOfLE hk).op ≫ g.app (op n)) b' :=
          (ConcreteCategory.congr_hom (g.naturality (homOfLE hk).op) b').symm
      _ = ConcreteCategory.hom (g.app (op n))
            (ConcreteCategory.hom (B.map (homOfLE hk).op) b') :=
          ConcreteCategory.comp_apply _ _ _
      _ = ConcreteCategory.hom (g.app (op n)) b := by rw [hb']
      _ = _ := hb
  rw [map_sub, hgnat]
  abel

/-- **Exchange of limit and cokernel under Mittag-Leffler hypotheses.** Suppose
`B ⟶ C ⟶ D` are maps of inverse systems of abelian groups which are levelwise exact at
`C`, `h` is levelwise surjective, the transition maps of `B` are surjective, and the
kernels of `g` satisfy the Mittag-Leffler condition (in the stabilized elementwise
form: for each `n` there is `m ≥ n` such that the image in level `n` of any element of
the kernel at level `m` is the image of a kernel element from every level `k ≥ n`).
Then `limMap h` induces an isomorphism from the cokernel of `limMap g`: every element
of `limit D` lifts to `limit C`, and elements of `limit C` killed by `limMap h` come
from `limit B`. -/
lemma surjective_limMap_and_exact
    (hcomp : ∀ (k : ℕᵒᵖ) (b : B.obj k), ConcreteCategory.hom (h.app k)
      (ConcreteCategory.hom (g.app k) b) = 0)
    (hexact : ∀ (k : ℕᵒᵖ) (c : C.obj k), ConcreteCategory.hom (h.app k) c = 0 →
      ∃ b : B.obj k, ConcreteCategory.hom (g.app k) b = c)
    (hsurj : ∀ k, Function.Surjective (ConcreteCategory.hom (h.app k)))
    (hB : ∀ n, Function.Surjective
      (ConcreteCategory.hom (SequentialSystem.transition B n)))
    (hker : ∀ n : ℕ, ∃ (m : ℕ) (hm : n ≤ m), ∀ (k : ℕ) (hk : n ≤ k),
      ∀ b : B.obj (op m), ConcreteCategory.hom (g.app (op m)) b = 0 →
        ∃ b' : B.obj (op k), ConcreteCategory.hom (g.app (op k)) b' = 0 ∧
          ConcreteCategory.hom (B.map (homOfLE hk).op) b' =
            ConcreteCategory.hom (B.map (homOfLE hm).op) b) :
    Function.Surjective (ConcreteCategory.hom (limMap h)) ∧
      ∀ c : (limit C : AddCommGrpCat.{w}), ConcreteCategory.hom (limMap h) c = 0 →
        ∃ b : (limit B : AddCommGrpCat.{w}), ConcreteCategory.hom (limMap g) b = c := by
  constructor
  · -- Surjectivity of `limMap h`, by a Mittag-Leffler correction recursion.
    intro t
    let y : ∀ n : ℕ, ToType (D.obj (op n)) :=
      fun n ↦ ConcreteCategory.hom (limit.π D (op n)) t
    have step : ∀ (n : ℕ) (cn : ToType (C.obj (op n))),
        ConcreteCategory.hom (h.app (op n)) cn = y n →
        ∃ cs : ToType (C.obj (op (n + 1))),
          ConcreteCategory.hom (h.app (op (n + 1))) cs = y (n + 1) ∧
          ConcreteCategory.hom (SequentialSystem.transition C n) cs = cn := by
      intro n cn hcn
      obtain ⟨z, hz⟩ := hsurj (op (n + 1)) (y (n + 1))
      have hnatz : ConcreteCategory.hom (h.app (op n))
          (ConcreteCategory.hom (SequentialSystem.transition C n) z) = y n := by
        calc ConcreteCategory.hom (h.app (op n))
              (ConcreteCategory.hom (SequentialSystem.transition C n) z)
            = ConcreteCategory.hom (SequentialSystem.transition C n ≫ h.app (op n))
                z :=
              (ConcreteCategory.comp_apply _ _ _).symm
          _ = ConcreteCategory.hom
                (h.app (op (n + 1)) ≫ SequentialSystem.transition D n) z :=
              ConcreteCategory.congr_hom (h.naturality (homOfLE (Nat.le_succ n)).op) z
          _ = ConcreteCategory.hom (SequentialSystem.transition D n)
                (ConcreteCategory.hom (h.app (op (n + 1))) z) :=
              ConcreteCategory.comp_apply _ _ _
          _ = ConcreteCategory.hom (SequentialSystem.transition D n) (y (n + 1)) := by
              rw [hz]
          _ = y n := transition_π_apply t n
      have h0 : ConcreteCategory.hom (h.app (op n))
          (cn - ConcreteCategory.hom (SequentialSystem.transition C n) z) = 0 := by
        rw [map_sub, hcn, hnatz, sub_self]
      obtain ⟨b, hb⟩ := hexact (op n) _ h0
      obtain ⟨b', hb'⟩ := hB n b
      have hgb' : ConcreteCategory.hom (SequentialSystem.transition C n)
          (ConcreteCategory.hom (g.app (op (n + 1))) b') =
          cn - ConcreteCategory.hom (SequentialSystem.transition C n) z := by
        calc ConcreteCategory.hom (SequentialSystem.transition C n)
              (ConcreteCategory.hom (g.app (op (n + 1))) b')
            = ConcreteCategory.hom
                (g.app (op (n + 1)) ≫ SequentialSystem.transition C n) b' :=
              (ConcreteCategory.comp_apply _ _ _).symm
          _ = ConcreteCategory.hom (SequentialSystem.transition B n ≫ g.app (op n))
                b' :=
              (ConcreteCategory.congr_hom (g.naturality (homOfLE (Nat.le_succ n)).op)
                b').symm
          _ = ConcreteCategory.hom (g.app (op n))
                (ConcreteCategory.hom (SequentialSystem.transition B n) b') :=
              ConcreteCategory.comp_apply _ _ _
          _ = ConcreteCategory.hom (g.app (op n)) b := by rw [hb']
          _ = cn - ConcreteCategory.hom (SequentialSystem.transition C n) z := hb
      refine ⟨z + ConcreteCategory.hom (g.app (op (n + 1))) b', ?_, ?_⟩
      · rw [map_add, hz, hcomp, add_zero]
      · rw [map_add, hgb']
        abel
    obtain ⟨c0, hc0⟩ := hsurj (op 0) (y 0)
    let c : ∀ n, {v : ToType (C.obj (op n)) //
        ConcreteCategory.hom (h.app (op n)) v = y n} :=
      fun n ↦ Nat.rec ⟨c0, hc0⟩
        (fun m ih ↦ ⟨(step m ih.val ih.property).choose,
          (step m ih.val ih.property).choose_spec.1⟩) n
    have hcc : ∀ n, ConcreteCategory.hom (SequentialSystem.transition C n)
        (c (n + 1)).val = (c n).val := fun n ↦ (step n (c n).val (c n).property).choose_spec.2
    obtain ⟨s, hs⟩ := exists_limit_elem (fun n ↦ (c n).val) hcc
    refine ⟨s, limMap_apply_eq h s t fun k ↦ ?_⟩
    calc ConcreteCategory.hom (h.app k) (ConcreteCategory.hom (limit.π C k) s)
        = ConcreteCategory.hom (h.app k) (c k.unop).val := by rw [hs k]
      _ = ConcreteCategory.hom (limit.π D k) t := (c k.unop).property
  · -- Exactness: elements of `limit C` killed by `limMap h` come from `limit B`, by
    -- a Mittag-Leffler eventual-image argument.
    intro t ht
    have hc0 : ∀ n : ℕ, ConcreteCategory.hom (h.app (op n))
        (ConcreteCategory.hom (limit.π C (op n)) t) = 0 := by
      intro n
      calc ConcreteCategory.hom (h.app (op n))
            (ConcreteCategory.hom (limit.π C (op n)) t)
          = ConcreteCategory.hom (limit.π C (op n) ≫ h.app (op n)) t :=
            (ConcreteCategory.comp_apply _ _ _).symm
        _ = ConcreteCategory.hom (limMap h ≫ limit.π D (op n)) t :=
            (ConcreteCategory.congr_hom (limMap_π h (op n)) t).symm
        _ = ConcreteCategory.hom (limit.π D (op n))
              (ConcreteCategory.hom (limMap h) t) :=
            ConcreteCategory.comp_apply _ _ _
        _ = ConcreteCategory.hom (limit.π D (op n)) 0 := by rw [ht]
        _ = 0 := map_zero _
    -- the components of `t` are compatible under all transition maps
    have htcomp : ∀ (a b : ℕ) (hab : a ≤ b),
        ConcreteCategory.hom (C.map (homOfLE hab).op)
          (ConcreteCategory.hom (limit.π C (op b)) t) =
          ConcreteCategory.hom (limit.π C (op a)) t := fun a b hab ↦
      (ConcreteCategory.comp_apply _ _ _).symm.trans
        (ConcreteCategory.congr_hom (limit.w C (homOfLE hab).op) t)
    -- every component of `t` admits a preimage at its own level
    have hfib : ∀ n : ℕ, ∃ b : ToType (B.obj (op n)),
        ConcreteCategory.hom (g.app (op n)) b =
          ConcreteCategory.hom (limit.π C (op n)) t :=
      fun n ↦ hexact (op n) _ (hc0 n)
    -- pushing a preimage of a component of `t` down a transition map yields a
    -- preimage of the corresponding component
    have hpush : ∀ (a b' : ℕ) (hab : a ≤ b') (c : ToType (B.obj (op b'))),
        ConcreteCategory.hom (g.app (op b')) c =
          ConcreteCategory.hom (limit.π C (op b')) t →
        ConcreteCategory.hom (g.app (op a))
          (ConcreteCategory.hom (B.map (homOfLE hab).op) c) =
          ConcreteCategory.hom (limit.π C (op a)) t := by
      intro a b' hab c hc
      calc ConcreteCategory.hom (g.app (op a))
            (ConcreteCategory.hom (B.map (homOfLE hab).op) c)
          = ConcreteCategory.hom (B.map (homOfLE hab).op ≫ g.app (op a)) c :=
            (ConcreteCategory.comp_apply _ _ _).symm
        _ = ConcreteCategory.hom (g.app (op b') ≫ C.map (homOfLE hab).op) c :=
            ConcreteCategory.congr_hom (g.naturality (homOfLE hab).op) c
        _ = ConcreteCategory.hom (C.map (homOfLE hab).op)
              (ConcreteCategory.hom (g.app (op b')) c) :=
            ConcreteCategory.comp_apply _ _ _
        _ = ConcreteCategory.hom (limit.π C (op a)) t := by
            rw [hc]; exact htcomp a b' hab
    -- pushing down in two stages agrees with pushing down at once
    have hfac : ∀ (a b' c' : ℕ) (h1 : a ≤ b') (h2 : b' ≤ c')
        (x : ToType (B.obj (op c'))),
        ConcreteCategory.hom (B.map (homOfLE (h1.trans h2)).op) x =
          ConcreteCategory.hom (B.map (homOfLE h1).op)
            (ConcreteCategory.hom (B.map (homOfLE h2).op) x) := by
      intro a b' c' h1 h2 x
      have hsplit : (homOfLE (h1.trans h2)).op =
          (homOfLE h2).op ≫ (homOfLE h1).op := rfl
      calc ConcreteCategory.hom (B.map (homOfLE (h1.trans h2)).op) x
          = ConcreteCategory.hom (B.map ((homOfLE h2).op ≫ (homOfLE h1).op)) x := by
            rw [hsplit]
        _ = ConcreteCategory.hom
              (B.map (homOfLE h2).op ≫ B.map (homOfLE h1).op) x := by
            rw [Functor.map_comp]
        _ = _ := ConcreteCategory.comp_apply _ _ _
    -- stabilization levels of the kernel system
    choose μ hμ hstab using hker
    -- the "eventual fiber" at level `n`: preimages of the component of `t` which come
    -- from a preimage at the stabilization level `μ n`
    set P : ∀ n : ℕ, ToType (B.obj (op n)) → Prop := fun n b ↦
      ∃ b₀ : ToType (B.obj (op (μ n))),
        ConcreteCategory.hom (g.app (op (μ n))) b₀ =
          ConcreteCategory.hom (limit.π C (op (μ n))) t ∧
        ConcreteCategory.hom (B.map (homOfLE (hμ n)).op) b₀ = b with hPdef
    -- elements of the eventual fiber are preimages of the components of `t`
    have hPfib : ∀ (n : ℕ) (b : ToType (B.obj (op n))), P n b →
        ConcreteCategory.hom (g.app (op n)) b =
          ConcreteCategory.hom (limit.π C (op n)) t := by
      rintro n b ⟨b₀, hb₀, rfl⟩
      exact hpush n (μ n) (hμ n) b₀ hb₀
    -- key step: an element of the eventual fiber at `n` is the image of an element of
    -- the fiber at any level `k ≥ μ n`
    have stepA : ∀ (n k : ℕ) (hk : μ n ≤ k) (b : ToType (B.obj (op n))), P n b →
        ∃ c : ToType (B.obj (op k)),
          ConcreteCategory.hom (g.app (op k)) c =
            ConcreteCategory.hom (limit.π C (op k)) t ∧
          ConcreteCategory.hom (B.map (homOfLE ((hμ n).trans hk)).op) c = b := by
      rintro n k hk b ⟨b₀, hb₀, rfl⟩
      obtain ⟨c₀, hc₀⟩ := hfib k
      -- the discrepancy at level `μ n` lies in the kernel of `g`
      have hdis : ConcreteCategory.hom (g.app (op (μ n)))
          (ConcreteCategory.hom (B.map (homOfLE hk).op) c₀ - b₀) = 0 := by
        rw [map_sub, hpush (μ n) k hk c₀ hc₀, hb₀, sub_self]
      obtain ⟨κ, hκ0, hκτ⟩ := hstab n k ((hμ n).trans hk) _ hdis
      refine ⟨c₀ - κ, ?_, ?_⟩
      · rw [map_sub, hκ0, sub_zero, hc₀]
      · rw [map_sub, hκτ, map_sub, ← hfac n (μ n) k (hμ n) hk c₀]
        abel
    -- the eventual fibers are nonempty and map onto each other under the transitions
    have stepB : ∀ (n : ℕ) (b : ToType (B.obj (op n))), P n b →
        ∃ b' : ToType (B.obj (op (n + 1))), P (n + 1) b' ∧
          ConcreteCategory.hom (SequentialSystem.transition B n) b' = b := by
      intro n b hb
      obtain ⟨c, hcfib, hcτ⟩ := stepA n (max (μ n) (μ (n + 1))) (le_max_left _ _) b hb
      have h1 : n + 1 ≤ max (μ n) (μ (n + 1)) := (hμ (n + 1)).trans (le_max_right _ _)
      refine ⟨ConcreteCategory.hom (B.map (homOfLE h1).op) c,
        ⟨ConcreteCategory.hom (B.map (homOfLE (le_max_right (μ n) (μ (n + 1)))).op) c,
          hpush (μ (n + 1)) _ (le_max_right _ _) c hcfib,
          (hfac (n + 1) (μ (n + 1)) _ (hμ (n + 1)) (le_max_right _ _) c).symm⟩, ?_⟩
      exact (hfac n (n + 1) _ (Nat.le_succ n) h1 c).symm.trans hcτ
    -- choose a compatible family of preimages through the eventual fibers
    obtain ⟨binit, hbinit⟩ := hfib (μ 0)
    have hP0 : P 0 (ConcreteCategory.hom (B.map (homOfLE (hμ 0)).op) binit) :=
      ⟨binit, hbinit, rfl⟩
    let b : ∀ n, {v : ToType (B.obj (op n)) // P n v} :=
      fun n ↦ Nat.rec ⟨_, hP0⟩
        (fun m ih ↦ ⟨(stepB m ih.val ih.property).choose,
          (stepB m ih.val ih.property).choose_spec.1⟩) n
    have hbc : ∀ n, ConcreteCategory.hom (SequentialSystem.transition B n)
        (b (n + 1)).val = (b n).val := fun n ↦ (stepB n (b n).val (b n).property).choose_spec.2
    obtain ⟨s, hs⟩ := exists_limit_elem (fun n ↦ (b n).val) hbc
    refine ⟨s, limMap_apply_eq g s t fun k ↦ ?_⟩
    calc ConcreteCategory.hom (g.app k) (ConcreteCategory.hom (limit.π B k) s)
        = ConcreteCategory.hom (g.app k) (b k.unop).val := by rw [hs k]
      _ = ConcreteCategory.hom (limit.π C k) t := hPfib k.unop _ (b k.unop).property

end AbChase

section Main

variable [EnoughInjectives A] [HasProductsOfShape ℕ A]

variable (Z : A)

/-- The connecting maps of the levelwise covariant long exact sequences assemble into a
morphism of systems. -/
noncomputable def levelDelta {SC : ShortComplex (ℕᵒᵖ ⥤ A)}
    (hSC : ∀ k : ℕᵒᵖ, (SC.map ((evaluation ℕᵒᵖ A).obj k)).ShortExact) (i : ℕ) :
    levelSystem Z SC.X₃ i ⟶ levelSystem Z SC.X₁ (i + 1) where
  app k := AddCommGrpCat.ofHom ((hSC k).extClass.postcomp Z rfl)
  naturality {k k'} f := by
    have hnat : (hSC k).extClass.comp (Ext.mk₀ (SC.X₁.map f)) (add_zero 1) =
        (Ext.mk₀ (SC.X₃.map f)).comp (hSC k').extClass (zero_add 1) :=
      ShortComplex.ShortExact.extClass_naturality (hSC k) (hSC k')
        (ShortComplex.homMk (SC.X₁.map f) (SC.X₂.map f) (SC.X₃.map f)
          (SC.f.naturality f) (SC.g.naturality f))
    apply ConcreteCategory.hom_ext
    intro x
    refine (ConcreteCategory.comp_apply _ _ _).trans
      (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
    change (Ext.comp x (Ext.mk₀ (SC.X₃.map f)) (add_zero i)).comp (hSC k').extClass rfl =
      Ext.comp (Ext.comp x (hSC k).extClass rfl) (Ext.mk₀ (SC.X₁.map f))
        (add_zero (i + 1))
    calc (Ext.comp x (Ext.mk₀ (SC.X₃.map f)) (add_zero i)).comp (hSC k').extClass rfl
        = Ext.comp x ((Ext.mk₀ (SC.X₃.map f)).comp (hSC k').extClass (zero_add 1))
            rfl :=
          Ext.comp_assoc_of_second_deg_zero _ _ _ _
      _ = Ext.comp x ((hSC k).extClass.comp (Ext.mk₀ (SC.X₁.map f)) (add_zero 1))
            rfl :=
          congrArg (fun e ↦ Ext.comp x e rfl) hnat.symm
      _ = Ext.comp (Ext.comp x (hSC k).extClass rfl) (Ext.mk₀ (SC.X₁.map f))
            (add_zero (i + 1)) :=
          (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

variable {SC : ShortComplex (ℕᵒᵖ ⥤ A)}

omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] [EnoughInjectives A] [HasProductsOfShape ℕ A] in
/-- Componentwise, `levelDelta` is postcomposition with the levelwise extension class. -/
lemma levelDelta_app_apply
    (hSCk : ∀ k : ℕᵒᵖ, (SC.map ((evaluation ℕᵒᵖ A).obj k)).ShortExact) (i : ℕ) (k : ℕᵒᵖ)
    (x : Ext Z (SC.X₃.obj k) i) :
    ConcreteCategory.hom ((levelDelta Z hSCk i).app k) x = x.comp (hSCk k).extClass rfl :=
  rfl

omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] [EnoughInjectives A] [HasProductsOfShape ℕ A] in
/-- Componentwise, whiskering `SC.g` with the `Ext`-functor is postcomposition with
`mk₀` of the corresponding component of `SC.g`. -/
lemma whiskerRight_extFunctorObj_app_apply (i : ℕ) (k : ℕᵒᵖ)
    (x : Ext Z (SC.X₂.obj k) i) :
    ConcreteCategory.hom ((Functor.whiskerRight SC.g (extFunctorObj Z i)).app k) x =
      x.comp (Ext.mk₀ ((SC.map ((evaluation ℕᵒᵖ A).obj k)).g)) (add_zero i) :=
  rfl

omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] [EnoughInjectives A] [HasProductsOfShape ℕ A] in
/-- The image of a levelwise `Hom`-class from the middle object dies under the
connecting map. -/
lemma levelDelta_comp_app_zero
    (hSCk : ∀ k : ℕᵒᵖ, (SC.map ((evaluation ℕᵒᵖ A).obj k)).ShortExact) (i : ℕ) (k : ℕᵒᵖ)
    (b : Ext Z (SC.X₂.obj k) i) :
    ConcreteCategory.hom ((levelDelta Z hSCk i).app k)
      (ConcreteCategory.hom ((Functor.whiskerRight SC.g (extFunctorObj Z i)).app k) b) =
      0 := by
  have h1 : ConcreteCategory.hom ((levelDelta Z hSCk i).app k)
      (ConcreteCategory.hom ((Functor.whiskerRight SC.g (extFunctorObj Z i)).app k) b) =
      (b.comp (Ext.mk₀ ((SC.map ((evaluation ℕᵒᵖ A).obj k)).g)) (add_zero i)).comp
        (hSCk k).extClass rfl := rfl
  rw [h1, Ext.comp_assoc_of_second_deg_zero, (hSCk k).comp_extClass, Ext.comp_zero]

omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] [EnoughInjectives A] [HasProductsOfShape ℕ A] in
/-- Levelwise exactness at the third object: classes killed by the connecting map come
from the middle object. -/
lemma exists_of_levelDelta_app_eq_zero
    (hSCk : ∀ k : ℕᵒᵖ, (SC.map ((evaluation ℕᵒᵖ A).obj k)).ShortExact) (i : ℕ) (k : ℕᵒᵖ)
    (c : Ext Z (SC.X₃.obj k) i)
    (hc : ConcreteCategory.hom ((levelDelta Z hSCk i).app k) c = 0) :
    ∃ b : Ext Z (SC.X₂.obj k) i,
      ConcreteCategory.hom ((Functor.whiskerRight SC.g (extFunctorObj Z i)).app k) b =
        c := by
  obtain ⟨b, hb⟩ := covariant_sequence_exact₃ Z (hSCk k) c rfl
    ((levelDelta_app_apply Z hSCk i k c).symm.trans hc)
  exact ⟨b, (whiskerRight_extFunctorObj_app_apply Z i k b).trans hb⟩

omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] [EnoughInjectives A] [HasProductsOfShape ℕ A] in
/-- The connecting map is levelwise surjective when the positive `Ext`-groups of the
middle levels vanish. -/
lemma surjective_levelDelta_app
    (hSCk : ∀ k : ℕᵒᵖ, (SC.map ((evaluation ℕᵒᵖ A).obj k)).ShortExact) (i : ℕ) (k : ℕᵒᵖ)
    (h₂ : Subsingleton (Ext Z (SC.X₂.obj k) (i + 1))) :
    Function.Surjective (ConcreteCategory.hom ((levelDelta Z hSCk i).app k)) := by
  intro ξ
  obtain ⟨x₃, hx₃⟩ := covariant_sequence_exact₁ Z (hSCk k) ξ (h₂.elim _ _) rfl
  exact ⟨x₃, (levelDelta_app_apply Z hSCk i k x₃).trans hx₃⟩

omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] [EnoughInjectives A] [HasProductsOfShape ℕ A] in
/-- The connecting map is levelwise injective in positive degrees when the `Ext`-groups
of the middle levels vanish there. -/
lemma injective_levelDelta_app
    (hSCk : ∀ k : ℕᵒᵖ, (SC.map ((evaluation ℕᵒᵖ A).obj k)).ShortExact) (j : ℕ) (k : ℕᵒᵖ)
    (h₂ : Subsingleton (Ext Z (SC.X₂.obj k) (j + 1))) :
    Function.Injective (ConcreteCategory.hom ((levelDelta Z hSCk (j + 1)).app k)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x₂, hx₂⟩ := covariant_sequence_exact₃ Z (hSCk k) x rfl
    ((levelDelta_app_apply Z hSCk (j + 1) k x).symm.trans hx)
  rw [← hx₂, h₂.elim x₂ 0, Ext.zero_comp]

omit [HasExt.{w} (ℕᵒᵖ ⥤ A)] [EnoughInjectives A] [HasProductsOfShape ℕ A] in
/-- Relative Mittag-Leffler input for `surjective_limMap_and_exact`: under the
Mittag-Leffler hypothesis on `Hom(Z, SC.X₁•)`, the kernels of the level maps from the
level system of the middle object to that of the third object satisfy the stabilized
elementwise Mittag-Leffler condition. -/
lemma exists_transition_preimage_ker
    (hSCk : ∀ k : ℕᵒᵖ, (SC.map ((evaluation ℕᵒᵖ A).obj k)).ShortExact)
    (hML : (levelSystem Z SC.X₁ 0 ⋙
      CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler) :
    ∀ n : ℕ, ∃ (m : ℕ) (hm : n ≤ m), ∀ (k : ℕ) (hk : n ≤ k),
      ∀ b : Ext Z (SC.X₂.obj (op m)) 0,
        ConcreteCategory.hom
          ((Functor.whiskerRight SC.g (extFunctorObj Z 0)).app (op m)) b = 0 →
        ∃ b' : Ext Z (SC.X₂.obj (op k)) 0,
          ConcreteCategory.hom
            ((Functor.whiskerRight SC.g (extFunctorObj Z 0)).app (op k)) b' = 0 ∧
          ConcreteCategory.hom ((levelSystem Z SC.X₂ 0).map (homOfLE hk).op) b' =
            ConcreteCategory.hom ((levelSystem Z SC.X₂ 0).map (homOfLE hm).op) b := by
  rw [isMittagLeffler_forget_iff] at hML
  intro n
  obtain ⟨m, hm, hstab⟩ := hML n
  refine ⟨m, hm, fun k hk b hb ↦ ?_⟩
  obtain ⟨w, hw⟩ := covariant_sequence_exact₂ Z (hSCk (op m)) b
    ((whiskerRight_extFunctorObj_app_apply Z 0 (op m) b).symm.trans hb)
  obtain ⟨w', hw'⟩ := hstab k hk w
  have hw'' : w'.comp (Ext.mk₀ (SC.X₁.map (homOfLE hk).op)) (add_zero 0) =
      w.comp (Ext.mk₀ (SC.X₁.map (homOfLE hm).op)) (add_zero 0) :=
    (levelSystem_map_apply 0 _ _).symm.trans
      (hw'.trans (levelSystem_map_apply 0 _ _))
  refine ⟨w'.comp (Ext.mk₀ (SC.f.app (op k))) (add_zero 0), ?_, ?_⟩
  · have h2 : SC.f.app (op k) ≫ SC.g.app (op k) = 0 := by
      rw [← NatTrans.comp_app, SC.zero, zero_app]
    calc ConcreteCategory.hom
          ((Functor.whiskerRight SC.g (extFunctorObj Z 0)).app (op k))
          (w'.comp (Ext.mk₀ (SC.f.app (op k))) (add_zero 0))
        = (w'.comp (Ext.mk₀ (SC.f.app (op k))) (add_zero 0)).comp
            (Ext.mk₀ (SC.g.app (op k))) (add_zero 0) := rfl
      _ = w'.comp ((Ext.mk₀ (SC.f.app (op k))).comp
            (Ext.mk₀ (SC.g.app (op k))) (zero_add 0)) (add_zero 0) :=
          Ext.comp_assoc_of_second_deg_zero _ _ _ _
      _ = 0 := by rw [Ext.mk₀_comp_mk₀, h2, Ext.mk₀_zero, Ext.comp_zero]
  · calc ConcreteCategory.hom ((levelSystem Z SC.X₂ 0).map (homOfLE hk).op)
          (w'.comp (Ext.mk₀ (SC.f.app (op k))) (add_zero 0))
        = (w'.comp (Ext.mk₀ (SC.f.app (op k))) (add_zero 0)).comp
            (Ext.mk₀ (SC.X₂.map (homOfLE hk).op)) (add_zero 0) := rfl
      _ = w'.comp ((Ext.mk₀ (SC.f.app (op k))).comp
            (Ext.mk₀ (SC.X₂.map (homOfLE hk).op)) (zero_add 0))
            (add_zero 0) := Ext.comp_assoc_of_second_deg_zero _ _ _ _
      _ = w'.comp ((Ext.mk₀ (SC.X₁.map (homOfLE hk).op)).comp
            (Ext.mk₀ (SC.f.app (op n))) (zero_add 0)) (add_zero 0) := by
          rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, SC.f.naturality]
      _ = (w'.comp (Ext.mk₀ (SC.X₁.map (homOfLE hk).op)) (add_zero 0)).comp
            (Ext.mk₀ (SC.f.app (op n))) (add_zero 0) :=
          (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
      _ = (w.comp (Ext.mk₀ (SC.X₁.map (homOfLE hm).op)) (add_zero 0)).comp
            (Ext.mk₀ (SC.f.app (op n))) (add_zero 0) :=
          congrArg (fun t : Ext Z (SC.X₁.obj (op n)) 0 ↦
            t.comp (Ext.mk₀ (SC.f.app (op n))) (add_zero 0)) hw''
      _ = w.comp ((Ext.mk₀ (SC.X₁.map (homOfLE hm).op)).comp
            (Ext.mk₀ (SC.f.app (op n))) (zero_add 0)) (add_zero 0) :=
          Ext.comp_assoc_of_second_deg_zero _ _ _ _
      _ = w.comp ((Ext.mk₀ (SC.f.app (op m))).comp
            (Ext.mk₀ (SC.X₂.map (homOfLE hm).op)) (zero_add 0)) (add_zero 0) := by
          rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, SC.f.naturality]
      _ = (w.comp (Ext.mk₀ (SC.f.app (op m))) (add_zero 0)).comp
            (Ext.mk₀ (SC.X₂.map (homOfLE hm).op)) (add_zero 0) :=
          (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
      _ = b.comp (Ext.mk₀ (SC.X₂.map (homOfLE hm).op)) (add_zero 0) :=
          congrArg (fun t : Ext Z (SC.X₂.obj (op m)) 0 ↦
            t.comp (Ext.mk₀ (SC.X₂.map (homOfLE hm).op)) (add_zero 0)) hw
      _ = ConcreteCategory.hom ((levelSystem Z SC.X₂ 0).map (homOfLE hm).op) b := rfl

end Main

end CategoryTheory.Abelian.Ext
