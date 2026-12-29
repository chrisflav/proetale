/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.ZMod

/-!
# Topological inverse-limit universal property of `ℤ_[ℓ]`

We show that the topology of the `ℓ`-adic integers `ℤ_[ℓ]` is the inverse limit topology
induced by the quotients `PadicInt.toZModPow n : ℤ_[ℓ] → ℤ/ℓⁿℤ`, and deduce that compatible
families of continuous maps `U → ℤ/ℓⁿℤ` correspond bijectively to continuous maps `U → ℤ_[ℓ]`.
-/

namespace PadicInt

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A map into `ℤ_[ℓ]` is continuous as soon as its compositions with all the projections
`toZModPow n` are continuous: the topology of `ℤ_[ℓ]` is the inverse limit topology. -/
lemma continuous_of_forall_continuous_toZModPow {U : Type*} [TopologicalSpace U]
    (f : U → ℤ_[ℓ]) (hf : ∀ n, Continuous fun x ↦ PadicInt.toZModPow n (f x)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  have hopen : IsOpen {x : U | PadicInt.toZModPow n (f x) = PadicInt.toZModPow n (f x₀)} :=
    (isOpen_discrete {PadicInt.toZModPow n (f x₀)}).preimage (hf n)
  have hmem : {x : U | PadicInt.toZModPow n (f x) = PadicInt.toZModPow n (f x₀)} ∈
      nhds x₀ := hopen.mem_nhds rfl
  refine Filter.eventually_of_mem hmem fun x hx ↦ ?_
  have h1 : PadicInt.toZModPow (p := ℓ) n (f x - f x₀) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hx
  have h2 : ‖f x - f x₀‖ ≤ (ℓ : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow (p := ℓ) n,
      RingHom.mem_ker]
    exact h1
  calc dist (f x) (f x₀) = ‖f x - f x₀‖ := dist_eq_norm _ _
    _ ≤ (ℓ : ℝ) ^ (-(n : ℤ)) := h2
    _ < ε := hn

/-- A compatible family of continuous maps `U → ℤ/ℓⁿℤ` arises from a unique continuous
map `U → ℤ_[ℓ]`. -/
theorem existsUnique_continuousMap_padicInt {U : Type*} [TopologicalSpace U]
    (g : ∀ n, C(U, ZMod (ℓ ^ n)))
    (hg : ∀ n, (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) ∘
      (g (n + 1)) = g n) :
    ∃! f : C(U, ℤ_[ℓ]), ∀ n x, PadicInt.toZModPow n (f x) = g n x := by
  have hg' : ∀ (x : U) (m n : ℕ) (h : m ≤ n),
      ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (g n x) = g m x := by
    intro x m n h
    induction n, h using Nat.le_induction with
    | base =>
      rw [ZMod.castHom_apply, ZMod.cast_id]
    | succ n hmn ih =>
      have h1 : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (g (n + 1) x) =
          g n x := congrFun (hg n) x
      have h2 : ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m))
            (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (g (n + 1) x)) =
          ZMod.castHom (pow_dvd_pow ℓ (hmn.trans (Nat.le_succ n))) (ZMod (ℓ ^ m))
            (g (n + 1) x) :=
        RingHom.congr_fun
          (ZMod.castHom_comp (pow_dvd_pow ℓ hmn) (pow_dvd_pow ℓ (Nat.le_succ n)))
          (g (n + 1) x)
      calc ZMod.castHom (pow_dvd_pow ℓ (hmn.trans (Nat.le_succ n))) (ZMod (ℓ ^ m))
            (g (n + 1) x)
          = ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m))
              (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (g (n + 1) x)) :=
            h2.symm
        _ = ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m)) (g n x) := by rw [h1]
        _ = g m x := ih
  let R : Subring (∀ n, ZMod (ℓ ^ n)) :=
    { carrier := {s | ∀ (m n : ℕ) (h : m ≤ n),
        ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (s n) = s m}
      one_mem' := fun m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) 1 = 1
        rw [map_one]
      mul_mem' := fun {a b} ha hb m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (a n * b n) = a m * b m
        rw [map_mul, ha m n h, hb m n h]
      zero_mem' := fun m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) 0 = 0
        rw [map_zero]
      add_mem' := fun {a b} ha hb m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (a n + b n) = a m + b m
        rw [map_add, ha m n h, hb m n h]
      neg_mem' := fun {a} ha m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (-(a n)) = -(a m)
        rw [map_neg, ha m n h] }
  have compat : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow ℓ hk) (ZMod (ℓ ^ k1))).comp
        ((Pi.evalRingHom (fun k ↦ ZMod (ℓ ^ k)) k2).comp R.subtype) =
      (Pi.evalRingHom (fun k ↦ ZMod (ℓ ^ k)) k1).comp R.subtype := by
    intro k1 k2 hk
    refine RingHom.ext fun s ↦ ?_
    exact s.property k1 k2 hk
  have hmem : ∀ x : U, (fun n ↦ g n x) ∈ R := fun x m n h ↦ hg' x m n h
  have hφ : ∀ (n : ℕ) (x : U),
      PadicInt.toZModPow n (PadicInt.lift compat ⟨fun k ↦ g k x, hmem x⟩) = g n x :=
    fun n x ↦ RingHom.congr_fun (PadicInt.lift_spec compat n) ⟨fun k ↦ g k x, hmem x⟩
  have hcont : Continuous fun x ↦ PadicInt.lift compat ⟨fun k ↦ g k x, hmem x⟩ :=
    continuous_of_forall_continuous_toZModPow ℓ _ fun n ↦
      (g n).continuous.congr fun x ↦ (hφ n x).symm
  refine ⟨⟨fun x ↦ PadicInt.lift compat ⟨fun k ↦ g k x, hmem x⟩, hcont⟩, hφ, ?_⟩
  intro f' hf'
  ext1 x
  exact PadicInt.ext_of_toZModPow.mp fun n ↦ (hf' n x).trans (hφ n x).symm

end PadicInt
