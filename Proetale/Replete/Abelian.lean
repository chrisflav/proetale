/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Proetale.Mathlib.CategoryTheory.Abelian.SequentialSystem
import Proetale.Replete.Basic

/-!
# Exactness of sequential limits in replete abelian categories

Let `B` be a replete abelian category (`IsReplete B`) with sequential limits (`ℕᵒᵖ`-limits).
We prove the general categorical versions of Bhatt–Scholze, Proposition 3.1.10:

- `CategoryTheory.IsReplete.shortExact_limMap`: the limit of a levelwise short exact sequence
  `0 → X₁ → X₂ → X₃ → 0` in `ℕᵒᵖ ⥤ B` is short exact whenever `X₁` has epimorphic transition
  maps.
- `CategoryTheory.IsReplete.shortExact_telescope`: when `B` also has countable products, for
  any inverse system `G : ℕᵒᵖ ⥤ B` with epimorphic transition maps, the Milnor telescope
  sequence `0 → lim G → ∏ Gₙ → ∏ Gₙ → 0` is short exact.
-/

universe v u

open CategoryTheory Limits Opposite

namespace CategoryTheory

section LimExact

variable {B : Type u} [Category.{v} B] [Abelian B] [HasLimitsOfShape ℕᵒᵖ B]

/-- **Exactness of sequential limits in a replete abelian category** (BS, Proposition 3.1.10):
if `T : ShortComplex (ℕᵒᵖ ⥤ B)` is levelwise short exact and `T.X₁` has epimorphic transition
maps, then `T.map lim` is short exact. -/
theorem IsReplete.shortExact_limMap [IsReplete B] {T : ShortComplex (ℕᵒᵖ ⥤ B)}
    (hTk : ∀ k : ℕᵒᵖ, (T.map ((evaluation ℕᵒᵖ B).obj k)).ShortExact)
    (hX₁ : ∀ n : ℕ, Epi (SequentialSystem.transition T.X₁ n)) :
    (T.map lim).ShortExact := by
  -- Step 1: `(T.map lim).f = limMap T.f` is the kernel of `(T.map lim).g = limMap T.g`.
  let liftApp {W : B} (h : W ⟶ (T.map lim).X₂) (hh : h ≫ (T.map lim).g = 0) (k : ℕᵒᵖ) :
      W ⟶ T.X₁.obj k :=
    (hTk k).fIsKernel.lift (KernelFork.ofι (h ≫ limit.π T.X₂ k) (by
      change (h ≫ limit.π T.X₂ k) ≫ T.g.app k = 0
      rw [Category.assoc, ← limMap_π, ← Category.assoc]
      change (h ≫ (T.map lim).g) ≫ limit.π T.X₃ k = 0
      rw [hh, zero_comp]))
  have hliftApp_fac : ∀ {W : B} (h : W ⟶ (T.map lim).X₂) (hh : h ≫ (T.map lim).g = 0) (k : ℕᵒᵖ),
      liftApp h hh k ≫ T.f.app k = h ≫ limit.π T.X₂ k :=
    fun h hh k ↦ (hTk k).fIsKernel.fac _ WalkingParallelPair.zero
  let liftCone {W : B} (h : W ⟶ (T.map lim).X₂) (hh : h ≫ (T.map lim).g = 0) : Cone T.X₁ :=
    { pt := W
      π :=
        { app := liftApp h hh
          naturality := fun k k' f ↦ by
            dsimp
            rw [Category.id_comp]
            have : Mono (T.f.app k') := (hTk k').mono_f
            rw [← cancel_mono (T.f.app k')]
            calc liftApp h hh k' ≫ T.f.app k'
                = h ≫ limit.π T.X₂ k' := hliftApp_fac h hh k'
              _ = h ≫ limit.π T.X₂ k ≫ T.X₂.map f := by rw [limit.w]
              _ = (liftApp h hh k ≫ T.f.app k) ≫ T.X₂.map f := by
                  rw [← Category.assoc, ← hliftApp_fac h hh k]
              _ = (liftApp h hh k ≫ T.X₁.map f) ≫ T.f.app k' := by
                  rw [Category.assoc, ← T.f.naturality f, Category.assoc] } }
  have hlim_fork : IsLimit (KernelFork.ofι (T.map lim).f (T.map lim).zero) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} h hh ↦ limit.lift T.X₁ (liftCone h hh))
      (fun {W} h hh ↦ by
        refine limit.hom_ext fun k ↦ ?_
        change (limit.lift T.X₁ (liftCone h hh) ≫ limMap T.f) ≫ limit.π T.X₂ k =
          h ≫ limit.π T.X₂ k
        rw [Category.assoc, limMap_π, limit.lift_π_assoc]
        exact hliftApp_fac h hh k)
      (fun {W} h hh m hm ↦ by
        refine limit.hom_ext fun k ↦ ?_
        rw [limit.lift_π]
        have : Mono (T.f.app k) := (hTk k).mono_f
        rw [← cancel_mono (T.f.app k)]
        calc (m ≫ limit.π T.X₁ k) ≫ T.f.app k
            = (m ≫ limMap T.f) ≫ limit.π T.X₂ k := by
                rw [Category.assoc, ← limMap_π, Category.assoc]
          _ = h ≫ limit.π T.X₂ k := congrArg (· ≫ limit.π T.X₂ k) hm
          _ = liftApp h hh k ≫ T.f.app k := (hliftApp_fac h hh k).symm)
  have hlim_mono : Mono (T.map lim).f := mono_of_isLimit_fork hlim_fork
  have hlim_exact : (T.map lim).Exact := ShortComplex.exact_of_f_is_kernel _ hlim_fork
  -- Step 2: `Epi (limMap T.g)`. Pull back `T.g : T.X₂ ⟶ T.X₃` along the counit
  -- `Δ(lim T.X₃) ⟶ T.X₃` in `ℕᵒᵖ ⥤ B`.
  let c₃ : (Functor.const ℕᵒᵖ).obj (limit T.X₃) ⟶ T.X₃ :=
    { app := fun k ↦ limit.π T.X₃ k
      naturality := fun _ _ f ↦ by simp }
  let P : ℕᵒᵖ ⥤ B := pullback T.g c₃
  let p₁ : P ⟶ T.X₂ := pullback.fst T.g c₃
  let p₂ : P ⟶ (Functor.const ℕᵒᵖ).obj (limit T.X₃) := pullback.snd T.g c₃
  let ι : T.X₁ ⟶ P := pullback.lift T.f 0 (by simp [T.zero])
  have hιp₁ : ι ≫ p₁ = T.f := pullback.lift_fst _ _ _
  have hιp₂ : ι ≫ p₂ = 0 := pullback.lift_snd _ _ _
  -- At every stage `k`, `0 → T.X₁(k) → P(k) → limit T.X₃ → 0` is short exact.
  let S (k : ℕᵒᵖ) : ShortComplex B :=
    ShortComplex.mk (ι.app k) (p₂.app k) (congrArg (fun η : T.X₁ ⟶ _ ↦ η.app k) hιp₂)
  have hSpb (k : ℕᵒᵖ) : IsPullback (p₁.app k) (p₂.app k) (T.g.app k) (c₃.app k) :=
    ((evaluation ℕᵒᵖ B).obj k).map_isPullback (IsPullback.of_hasPullback T.g c₃)
  have hS_epi (k : ℕᵒᵖ) : Epi (S k).g := by
    have : Epi (T.g.app k) := (hTk k).epi_g
    exact Abelian.epi_snd_of_isLimit (T.g.app k) (c₃.app k) (hSpb k).isLimit
  have hS_exact (k : ℕᵒᵖ) : (S k).Exact := by
    refine ShortComplex.exact_of_f_is_kernel (S k)
      (KernelFork.IsLimit.ofι (ι.app k) (S k).zero
        (fun {W} h hh ↦ ?_) (fun {W} h hh ↦ ?_) (fun {W} h hh m hm ↦ ?_))
    · have hg0 : (h ≫ p₁.app k) ≫ T.g.app k = 0 := by
        rw [Category.assoc, (hSpb k).w, reassoc_of% hh, zero_comp]
      exact (hTk k).fIsKernel.lift (KernelFork.ofι (h ≫ p₁.app k) hg0)
    · refine (hSpb k).hom_ext ?_ ?_
      · rw [Category.assoc, show ι.app k ≫ p₁.app k = T.f.app k from
          congrArg (fun η : T.X₁ ⟶ _ ↦ η.app k) hιp₁]
        exact (hTk k).fIsKernel.fac _ WalkingParallelPair.zero
      · rw [Category.assoc, show ι.app k ≫ p₂.app k = 0 from (S k).zero, comp_zero, hh]
    · have hm' : m ≫ T.f.app k = h ≫ p₁.app k := by
        rw [← show ι.app k ≫ p₁.app k = T.f.app k from
          congrArg (fun η : T.X₁ ⟶ _ ↦ η.app k) hιp₁, ← Category.assoc, hm]
      have : Mono (T.f.app k) := (hTk k).mono_f
      rw [← cancel_mono (T.f.app k), hm']
      exact ((hTk k).fIsKernel.fac (KernelFork.ofι (h ≫ p₁.app k) _) WalkingParallelPair.zero).symm
  -- Hence `P` has epimorphic transition maps, by the short five lemma.
  have hP_epi : ∀ n : ℕ, Epi (SequentialSystem.transition P n) := by
    intro n
    let φ : S (op (n + 1)) ⟶ S (op n) :=
      ShortComplex.homMk (SequentialSystem.transition T.X₁ n)
        (SequentialSystem.transition P n) (𝟙 (limit T.X₃))
        (ι.naturality (homOfLE n.le_succ).op)
        (by simp [S, p₂])
    have hτ₁ : Epi φ.τ₁ := hX₁ n
    have hτ₃ : Epi φ.τ₃ := inferInstanceAs (Epi (𝟙 (limit T.X₃)))
    exact ShortComplex.epi_of_epi_of_epi_of_epi φ (hS_exact (op n)) (hS_epi (op (n + 1))) hτ₁ hτ₃
  -- By repleteness of `B`, `limit.π P (op 0)` is an epimorphism.
  have hπ0 : Epi (limit.π P (op 0)) :=
    IsReplete.epi_pi_app_of_forall_epi_map P hP_epi (limit.cone P) (limit.isLimit P) 0
  -- Show `limMap p₁ ≫ limMap T.g = limit.π P (op 0) ≫ p₂.app (op 0)`.
  have hfac : limMap p₁ ≫ limMap T.g = limit.π P (op 0) ≫ p₂.app (op 0) := by
    refine limit.hom_ext fun ⟨n⟩ ↦ ?_
    have hconst : limit.π P (op n) ≫ p₂.app (op n) = limit.π P (op 0) ≫ p₂.app (op 0) := by
      have hw : limit.π P (op n) ≫ P.map (homOfLE (Nat.zero_le n)).op = limit.π P (op 0) :=
        limit.w P (homOfLE (Nat.zero_le n)).op
      rw [← hw, Category.assoc]
      have hnat := p₂.naturality (homOfLE (Nat.zero_le n)).op
      simp [hnat]
    have hpb_n : p₁.app (op n) ≫ T.g.app (op n) = p₂.app (op n) ≫ limit.π T.X₃ (op n) :=
      congrArg (fun η : P ⟶ T.X₃ ↦ η.app (op n)) (pullback.condition (f := T.g) (g := c₃))
    calc (limMap p₁ ≫ limMap T.g) ≫ limit.π T.X₃ (op n)
        = limMap p₁ ≫ limit.π T.X₂ (op n) ≫ T.g.app (op n) := by rw [Category.assoc, limMap_π]
      _ = (limit.π P (op n) ≫ p₁.app (op n)) ≫ T.g.app (op n) := by rw [← Category.assoc, limMap_π]
      _ = (limit.π P (op n) ≫ p₂.app (op n)) ≫ limit.π T.X₃ (op n) := by
            rw [Category.assoc, hpb_n, Category.assoc]
      _ = (limit.π P (op 0) ≫ p₂.app (op 0)) ≫ limit.π T.X₃ (op n) := by rw [hconst]
  have hepi_g : Epi (T.map lim).g := by
    have : Epi (p₂.app (op 0)) := hS_epi (op 0)
    have : Epi (limit.π P (op 0) ≫ p₂.app (op 0)) := epi_comp _ _
    exact epi_of_epi_fac hfac
  exact ShortComplex.ShortExact.mk' hlim_exact hlim_mono hepi_g

end LimExact

section Telescope

variable {B : Type u} [Category.{v} B] [Abelian B]
variable [HasLimitsOfShape ℕᵒᵖ B] [HasProductsOfShape ℕ B]

namespace SequentialSystem

variable (G : ℕᵒᵖ ⥤ B)

/-- The canonical morphism `lim G ⟶ ∏ₙ G.obj (op n)` given by the limit projections. -/
noncomputable def limToPi : (lim.obj G : B) ⟶ ∏ᶜ fun n : ℕ ↦ G.obj (op n) :=
  Pi.lift fun n ↦ limit.π G (op n)

/-- The telescope endomorphism `1 - shift` of `∏ₙ G.obj (op n)`. -/
noncomputable def telescope :
    (∏ᶜ fun n : ℕ ↦ G.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ G.obj (op n) :=
  Pi.lift fun n ↦
    Pi.π (fun m : ℕ ↦ G.obj (op m)) n -
      Pi.π (fun m : ℕ ↦ G.obj (op m)) (n + 1) ≫ transition G n

omit [Abelian B] in
@[reassoc (attr := simp)]
lemma limToPi_π (n : ℕ) :
    limToPi G ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n = limit.π G (op n) := by
  simp [limToPi]

omit [HasLimitsOfShape ℕᵒᵖ B] in
@[reassoc (attr := simp)]
lemma telescope_comp_π (n : ℕ) :
    telescope G ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n =
      Pi.π (fun m : ℕ ↦ G.obj (op m)) n -
        Pi.π (fun m : ℕ ↦ G.obj (op m)) (n + 1) ≫ transition G n := by
  simp [telescope]

@[reassoc (attr := simp)]
lemma limToPi_comp_telescope : limToPi G ≫ telescope G = 0 := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  rw [Category.assoc, telescope_comp_π, Preadditive.comp_sub, zero_comp, limToPi_π,
    ← Category.assoc, limToPi_π, sub_eq_zero]
  exact (limit.w G (homOfLE (Nat.le_succ n)).op).symm

/-- Truncated finite product diagram `m ↦ ∏_{i : Fin (s m)} G.obj (op i)` for a monotone
`s : ℕ → ℕ`. -/
private noncomputable def truncProd (s : ℕ → ℕ) (hs : Monotone s) : ℕᵒᵖ ⥤ B where
  obj m := ∏ᶜ fun i : Fin (s m.unop) ↦ G.obj (op i.val)
  map {m₁ m₂} f :=
    Pi.lift fun i : Fin (s m₂.unop) ↦
      Pi.π (fun j : Fin (s m₁.unop) ↦ G.obj (op j.val))
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (hs (leOfHom f.unop))⟩
  map_id m := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp
  map_comp f g := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp

/-- `limit (truncProd G (· + 1))` is canonically isomorphic to `∏ₙ G.obj (op n)`. -/
private noncomputable def piIsoLimitTruncProdSucc :
    (∏ᶜ fun n : ℕ ↦ G.obj (op n)) ≅
      limit (truncProd G (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1)) where
  hom := limit.lift (truncProd G (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1))
    { pt := ∏ᶜ fun n : ℕ ↦ G.obj (op n)
      π :=
        { app := fun m ↦ Pi.lift fun i : Fin (m.unop + 1) ↦
            Pi.π (fun n : ℕ ↦ G.obj (op n)) i.val
          naturality := fun _ _ _ ↦ by
            refine Pi.hom_ext _ _ fun i ↦ ?_
            simp [truncProd] } }
  inv := Pi.lift fun n ↦
    limit.π (truncProd G (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1)) (op n) ≫
      Pi.π (fun j : Fin (n + 1) ↦ G.obj (op j.val)) (Fin.last n)
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    simp
  inv_hom_id := by
    refine limit.hom_ext fun ⟨m⟩ ↦ Pi.hom_ext _ _ fun i ↦ ?_
    have hw := limit.w (truncProd G (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1))
      (homOfLE (Nat.le_of_lt_succ i.isLt)).op
    simp only [Category.assoc, Category.id_comp, limit.lift_π]
    dsimp only [Fan.mk_pt, Fan.mk_π_app]
    simp only [limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
    rw [← hw, Category.assoc]
    simp [truncProd]

/-- `limit (truncProd G id)` is canonically isomorphic to `∏ₙ G.obj (op n)`. -/
private noncomputable def limitTruncProdIdIsoPi :
    limit (truncProd G id monotone_id) ≅ ∏ᶜ fun n : ℕ ↦ G.obj (op n) where
  hom := Pi.lift fun n ↦
    limit.π (truncProd G id monotone_id) (op (n + 1)) ≫
      Pi.π (fun j : Fin (n + 1) ↦ G.obj (op j.val)) (Fin.last n)
  inv := limit.lift (truncProd G id monotone_id)
    { pt := ∏ᶜ fun n : ℕ ↦ G.obj (op n)
      π :=
        { app := fun m ↦ Pi.lift fun i : Fin m.unop ↦
            Pi.π (fun n : ℕ ↦ G.obj (op n)) i.val
          naturality := fun _ _ _ ↦ by
            refine Pi.hom_ext _ _ fun i ↦ ?_
            simp [truncProd] } }
  hom_inv_id := by
    refine limit.hom_ext fun ⟨m⟩ ↦ Pi.hom_ext _ _ fun i ↦ ?_
    have hw := limit.w (truncProd G id monotone_id) (homOfLE (Nat.succ_le_of_lt i.isLt)).op
    simp only [Category.assoc, Category.id_comp, limit.lift_π]
    dsimp only [Fan.mk_pt, Fan.mk_π_app]
    simp only [limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
    rw [← hw, Category.assoc]
    simp [truncProd]
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    simp

/-- `SequentialSystem.limToPi G` is the kernel of `SequentialSystem.telescope G` in any abelian
category with `ℕᵒᵖ`-limits and `ℕ`-products. -/
noncomputable def limToPiIsKernel (G : ℕᵒᵖ ⥤ B) :
    IsLimit (KernelFork.ofι (limToPi G) (limToPi_comp_telescope G)) := by
  have hcompat : ∀ {Z : B} (h : Z ⟶ ∏ᶜ fun n : ℕ ↦ G.obj (op n)),
      h ≫ telescope G = 0 → ∀ n,
      (h ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) (n + 1)) ≫ transition G n =
        h ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n := by
    intro Z h hh n
    have hc : h ≫ telescope G ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n = 0 := by
      rw [← Category.assoc, hh, zero_comp]
    rw [telescope_comp_π, Preadditive.comp_sub, sub_eq_zero] at hc
    rw [Category.assoc]
    exact hc.symm
  refine KernelFork.IsLimit.ofι _ _
    (fun {Z} h hh ↦ limit.lift G
      ⟨Z, natTransOfSucc
        (fun n ↦ h ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n) (hcompat h hh)⟩)
    (fun {Z} h hh ↦ ?_) (fun {Z} h hh m hm ↦ ?_)
  · refine Pi.hom_ext _ _ fun n ↦ ?_
    rw [Category.assoc, limToPi_π, limit.lift_π]
    rfl
  · refine limit.hom_ext fun ⟨n⟩ ↦ ?_
    rw [limit.lift_π]
    change m ≫ limit.π G (op n) = h ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n
    rw [← limToPi_π, ← Category.assoc, hm]

end SequentialSystem

/-- **Exactness of the Milnor telescope sequence in a replete abelian category** (BS,
Proposition 3.1.10): for any inverse system `G : ℕᵒᵖ ⥤ B` with epimorphic transition maps in a
replete abelian category `B` with countable products, the sequence
`0 ⟶ lim G ⟶ ∏ Gₙ ⟶ ∏ Gₙ ⟶ 0` is short exact. -/
theorem IsReplete.shortExact_telescope [IsReplete B] (G : ℕᵒᵖ ⥤ B)
    (hG : ∀ n, Epi (SequentialSystem.transition G n)) :
    (ShortComplex.mk (SequentialSystem.limToPi G) (SequentialSystem.telescope G)
      (SequentialSystem.limToPi_comp_telescope G)).ShortExact := by
  have hfork := SequentialSystem.limToPiIsKernel G
  have hmono : Mono (SequentialSystem.limToPi G) := mono_of_isLimit_fork hfork
  have hexact : (ShortComplex.mk (SequentialSystem.limToPi G) (SequentialSystem.telescope G)
      (SequentialSystem.limToPi_comp_telescope G)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hfork
  -- Step 2: `Epi (telescope G)` follows by applying `IsReplete.shortExact_limMap` to the
  -- truncated finite-product short exact sequence
  -- `0 → G → truncProd G (· + 1) → truncProd G id → 0`.
  let A : ℕᵒᵖ ⥤ B := SequentialSystem.truncProd G (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1)
  let D : ℕᵒᵖ ⥤ B := SequentialSystem.truncProd G id monotone_id
  let ι : G ⟶ A :=
    { app := fun m ↦ Pi.lift fun i : Fin (m.unop + 1) ↦
        G.map (homOfLE (Nat.le_of_lt_succ i.isLt)).op
      naturality := fun m₁ m₂ f ↦ by
        refine Pi.hom_ext _ _ fun i ↦ ?_
        simp only [A, SequentialSystem.truncProd, Category.assoc, limit.lift_π, Fan.mk_pt,
          Fan.mk_π_app]
        rw [← G.map_comp]
        rfl }
  let τ : A ⟶ D :=
    { app := fun m ↦ Pi.lift fun i : Fin m.unop ↦
        Pi.π (fun j : Fin (m.unop + 1) ↦ G.obj (op j.val)) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
          Pi.π (fun j : Fin (m.unop + 1) ↦ G.obj (op j.val)) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≫
            SequentialSystem.transition G i.val
      naturality := fun m₁ m₂ f ↦ by
        refine Pi.hom_ext _ _ fun i ↦ ?_
        simp [A, D, SequentialSystem.truncProd] }
  have hιτ : ι ≫ τ = 0 := by
    ext ⟨m⟩
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [NatTrans.comp_app, NatTrans.app_zero, zero_comp, Category.assoc, ι, τ,
      limit.lift_π, Fan.mk_pt, Fan.mk_π_app, Preadditive.comp_sub, sub_eq_zero]
    rw [← Category.assoc]
    simp only [limit.lift_π, Fan.mk_pt, Fan.mk_π_app, ← G.map_comp]
    rfl
  let T : ShortComplex (ℕᵒᵖ ⥤ B) := ShortComplex.mk ι τ hιτ
  have hTk : ∀ k : ℕᵒᵖ, (T.map ((evaluation ℕᵒᵖ B).obj k)).ShortExact := by
    intro ⟨m⟩
    -- `ι.app (op m)` is the kernel of `τ.app (op m)`.
    have hker : IsLimit (KernelFork.ofι (ι.app (op m))
        (congrArg (fun η : G ⟶ D ↦ η.app (op m)) hιτ)) := by
      refine KernelFork.IsLimit.ofι _ _
        (fun {Z} h _ ↦ h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m))
        (fun {Z} h hh ↦ ?_) (fun {Z} h _ s hs ↦ ?_)
      · refine Pi.hom_ext _ _ fun i ↦ ?_
        simp only [ι, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
        -- Downwards induction from `m` to `i.val`.
        have hdown : ∀ (d : ℕ) (hd : m - d ≤ m),
            h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) ⟨m - d, Nat.lt_succ_of_le hd⟩ =
              (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m)) ≫
                G.map (homOfLE hd).op := by
          intro d
          induction d with
          | zero =>
            intro hd
            have hstep : ∀ (a : ℕ) (ha : a = m) (hle : a ≤ m),
                h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) ⟨a, Nat.lt_succ_of_le hle⟩ =
                  (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m)) ≫
                    G.map (homOfLE hle).op := by
              intro a ha hle
              subst ha
              have hid : (homOfLE hle).op = 𝟙 (op a) := by
                rw [Subsingleton.elim (homOfLE hle) (𝟙 a), op_id]
              rw [hid]
              simp [Fin.last]
            exact hstep (m - 0) (Nat.sub_zero m) hd
          | succ d ih =>
            intro hd
            by_cases hdm : d < m
            · have hle : m - d ≤ m := Nat.sub_le m d
              let idx : Fin m := ⟨m - (d + 1), by omega⟩
              have hc : h ≫ τ.app (op m) ≫
                  Pi.π (fun j : Fin m ↦ G.obj (op j.val)) idx = 0 := by
                rw [← Category.assoc, hh, zero_comp]
              have hc0 : h ≫ (Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val))
                    ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ -
                  Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val))
                    ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ ≫
                    SequentialSystem.transition G idx.val) = 0 := by
                simpa [τ] using hc
              rw [Preadditive.comp_sub, sub_eq_zero] at hc0
              have hsucc_eq : ∀ (a : ℕ) (ha : a = m - d) (hale : a ≤ m) (hle1 : m - (d + 1) ≤ a),
                  (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) ⟨a, Nat.lt_succ_of_le hale⟩) ≫
                    G.map (homOfLE hle1).op =
                  (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m)) ≫
                    G.map (homOfLE hd).op := by
                intro a ha hale hle1
                subst ha
                rw [ih hale, Category.assoc, ← G.map_comp]
                rfl
              have hstep_le : m - (d + 1) + 1 ≤ m := by omega
              have hstep_eq : m - (d + 1) + 1 = m - d := by omega
              have hc' : h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val))
                  ⟨m - (d + 1), Nat.lt_succ_of_le hd⟩ =
                  (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val))
                    ⟨m - (d + 1) + 1, Nat.lt_succ_of_le hstep_le⟩) ≫
                    SequentialSystem.transition G (m - (d + 1)) := by
                simpa [idx, Category.assoc] using hc0
              exact hc'.trans (hsucc_eq (m - (d + 1) + 1) hstep_eq hstep_le (Nat.le_succ _))
            · have hle : m - d ≤ m := Nat.sub_le m d
              have haux : ∀ (a : ℕ) (ha : a = m - d) (hale : a ≤ m),
                  h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) ⟨a, Nat.lt_succ_of_le hale⟩ =
                    (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m)) ≫
                      G.map (homOfLE hale).op := by
                intro a ha hale
                subst ha
                exact ih hale
              exact haux (m - (d + 1)) (by omega) hd
        have h1 := hdown (m - i.val) (by omega)
        have h2 : ∀ (b : ℕ) (hb : b = i.val) (hble : b ≤ m),
            h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) ⟨b, Nat.lt_succ_of_le hble⟩ =
              (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m)) ≫
                G.map (homOfLE hble).op →
            (h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m)) ≫
              G.map (homOfLE (Nat.le_of_lt_succ i.isLt)).op =
            h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) i := by
          intro b hb hble hEq
          have hfin : (⟨b, Nat.lt_succ_of_le hble⟩ : Fin (m + 1)) = i := Fin.ext hb
          subst hb
          exact hEq.symm
        rw [← Category.assoc]
        exact h2 (m - (m - i.val)) (Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)) (by omega) h1
      · calc s = s ≫ 𝟙 (G.obj (op m)) := (Category.comp_id s).symm
          _ = s ≫ G.map (homOfLE (le_refl m)).op := by
              rw [Subsingleton.elim (homOfLE (le_refl m)) (𝟙 m), op_id, G.map_id]
          _ = s ≫ ι.app (op m) ≫
                Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m) := by
              simp [ι]
          _ = h ≫ Pi.π (fun j : Fin (m + 1) ↦ G.obj (op j.val)) (Fin.last m) := by
              rw [← Category.assoc, hs]
    -- `τ.app (op m)` is a split epimorphism via the telescoping section
    -- `s_k = ∑_{j ≥ k} π_j ≫ G(k ≤ j)`.
    let sec : D.obj (op m) ⟶ A.obj (op m) :=
      Pi.lift fun k : Fin (m + 1) ↦
        ∑ j : Fin m, if hkj : k.val ≤ j.val then
          Pi.π (fun l : Fin m ↦ G.obj (op l.val)) j ≫ G.map (homOfLE hkj).op
        else 0
    have hsec : sec ≫ τ.app (op m) = 𝟙 _ := by
      refine Pi.hom_ext _ _ fun i ↦ ?_
      rw [Category.id_comp, Category.assoc]
      simp only [τ, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, Preadditive.comp_sub, ← Category.assoc,
        sec]
      simp only [Preadditive.sum_comp]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin m,
          (if h : i.val ≤ j.val then
            Pi.π (fun l : Fin m ↦ G.obj (op l.val)) j ≫ G.map (homOfLE h).op else 0) -
          (if h : i.val + 1 ≤ j.val then
            Pi.π (fun l : Fin m ↦ G.obj (op l.val)) j ≫ G.map (homOfLE h).op else 0) ≫
            SequentialSystem.transition G i.val =
          if j = i then Pi.π (fun l : Fin m ↦ G.obj (op l.val)) i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          have h1 : j.val ≤ j.val := le_refl _
          have h2 : ¬ j.val + 1 ≤ j.val := Nat.not_succ_le_self _
          simp only [dite_eq_left h1, dite_eq_right h2, zero_comp, sub_zero, ite_true]
          rw [Subsingleton.elim (homOfLE h1) (𝟙 j.val), op_id, G.map_id, Category.comp_id]
        · simp only [ite_eq_right hji]
          by_cases hlt : i.val ≤ j.val
          · have hlt' : i.val + 1 ≤ j.val :=
              Nat.succ_le_of_lt (lt_of_le_of_ne hlt (fun heq ↦ hji (Fin.ext heq.symm)))
            simp only [dite_eq_left hlt, dite_eq_left hlt', Category.assoc, ← G.map_comp]
            exact sub_self _
          · have hlt' : ¬ i.val + 1 ≤ j.val := fun h ↦ hlt (Nat.le_of_succ_le h)
            simp only [dite_eq_right hlt, dite_eq_right hlt', zero_comp, sub_self]
      simp_rw [hterm]
      simp
    have hsplit : Epi (τ.app (op m)) := epi_of_epi_fac hsec
    exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel _ hker) (mono_of_isLimit_fork hker) hsplit
  have hTL : (T.map lim).ShortExact := IsReplete.shortExact_limMap hTk hG
  have hlimτ : Epi (limMap τ) := hTL.epi_g
  have htel : (SequentialSystem.piIsoLimitTruncProdSucc G).hom ≫ limMap τ ≫
      (SequentialSystem.limitTruncProdIdIsoPi G).hom = SequentialSystem.telescope G := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    calc ((SequentialSystem.piIsoLimitTruncProdSucc G).hom ≫ limMap τ ≫
            (SequentialSystem.limitTruncProdIdIsoPi G).hom) ≫
            Pi.π (fun m : ℕ ↦ G.obj (op m)) n
        = (SequentialSystem.piIsoLimitTruncProdSucc G).hom ≫ (limMap τ ≫
            limit.π D (op (n + 1))) ≫
            Pi.π (fun j : Fin (n + 1) ↦ G.obj (op j.val)) (Fin.last n) := by
          simp [SequentialSystem.limitTruncProdIdIsoPi, D]
      _ = ((SequentialSystem.piIsoLimitTruncProdSucc G).hom ≫ limit.π A (op (n + 1))) ≫
            (τ.app (op (n + 1)) ≫
              Pi.π (fun j : Fin (n + 1) ↦ G.obj (op j.val)) (Fin.last n)) := by
          rw [limMap_π]; simp only [Category.assoc]; rfl
      _ = SequentialSystem.telescope G ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n := by
          simp [SequentialSystem.piIsoLimitTruncProdSucc, SequentialSystem.telescope, A, τ,
            Fin.last, Preadditive.comp_sub]
  have hepi : Epi (SequentialSystem.telescope G) := by
    rw [← htel]
    exact epi_comp _ _
  exact ShortComplex.ShortExact.mk' hexact hmono hepi

end Telescope

end CategoryTheory
