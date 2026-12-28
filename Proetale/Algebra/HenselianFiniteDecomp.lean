/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nakayama
import Proetale.Algebra.IntegralLocal

/-!
# Finite algebras over Henselian local rings

We prove [Stacks 04GH (1)](https://stacks.math.columbia.edu/tag/04GH):

* `HenselianLocalRing.exists_pi_of_finite`: a finite algebra over a Henselian local ring
  decomposes as a finite product of Henselian local rings, each finite over the base.
-/

universe u

open TensorProduct

namespace HenselianLocalRing

section PiOfFinite

open Polynomial IsLocalRing

private lemma aeval_mem_ideal_map_of_coeff_mem {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (q : R[X]) (hq : ∀ n, q.coeff n ∈ I) (x : S) :
    aeval x q ∈ I.map (algebraMap R S) := by
  rw [q.as_sum_support_C_mul_X_pow, map_sum]
  refine Ideal.sum_mem _ fun n _ ↦ ?_
  rw [map_mul, aeval_C]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hq n))

private lemma isCoprime_of_isCoprime_map_residueField {R : Type u} [CommRing R] [IsLocalRing R]
    {p₁ p₂ : R[X]} (hp₁ : p₁.Monic)
    (hco : IsCoprime (p₁.map (algebraMap R (maximalIdeal R).ResidueField))
      (p₂.map (algebraMap R (maximalIdeal R).ResidueField))) :
    IsCoprime p₁ p₂ := by
  by_cases hd : p₁.natDegree = 0
  · rw [hp₁.natDegree_eq_zero.mp hd]
    exact isCoprime_one_left
  · let A := AdjoinRoot p₁
    have hfin : Module.Finite R A :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis' hp₁).basis
    let N : Submodule R A :=
      (Ideal.span ({AdjoinRoot.mk p₁ p₂} : Set A)).restrictScalars R
    obtain ⟨ub, vb, huv⟩ := hco
    obtain ⟨u, hu⟩ := Polynomial.map_surjective _
      (Ideal.algebraMap_residueField_surjective (maximalIdeal R)) ub
    obtain ⟨v, hv⟩ := Polynomial.map_surjective _
      (Ideal.algebraMap_residueField_surjective (maximalIdeal R)) vb
    let q : R[X] := 1 - (u * p₁ + v * p₂)
    have hq_coeff : ∀ n, q.coeff n ∈ maximalIdeal R := by
      intro n
      rw [← Ideal.algebraMap_residueField_eq_zero, ← coeff_map]
      have hq0 : q.map (algebraMap R (maximalIdeal R).ResidueField) = 0 := by
        simp [q, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, hu, hv, huv]
      rw [hq0, coeff_zero]
    have h1 : (1 : A) ∈ N ⊔ (maximalIdeal R • (⊤ : Submodule R A)) := by
      have hsplit : (1 : A) = AdjoinRoot.mk p₁ v * AdjoinRoot.mk p₁ p₂ + AdjoinRoot.mk p₁ q := by
        have : (1 : R[X]) = u * p₁ + v * p₂ + q := by simp [q]
        conv_lhs => rw [← map_one (AdjoinRoot.mk p₁), this]
        simp [AdjoinRoot.mk_self]
      rw [hsplit]
      refine Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) ?_
      have hqA : AdjoinRoot.mk p₁ q = aeval (AdjoinRoot.root p₁) q :=
        (AdjoinRoot.aeval_eq q).symm
      rw [hqA, q.as_sum_support_C_mul_X_pow, map_sum]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      rw [map_mul, aeval_C, ← Algebra.smul_def]
      exact Submodule.smul_mem_smul (hq_coeff n) trivial
    have htop : (⊤ : Submodule R A) ≤ N ⊔ (maximalIdeal R • (⊤ : Submodule R A)) := by
      intro a _
      have hmul : ∀ x ∈ N ⊔ (maximalIdeal R • (⊤ : Submodule R A)),
          a * x ∈ N ⊔ (maximalIdeal R • (⊤ : Submodule R A)) := by
        intro x hx
        rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
        rw [mul_add]
        refine Submodule.add_mem_sup (Ideal.mul_mem_left _ a hy) ?_
        refine Submodule.smul_induction_on hz (fun r hr b _ ↦ ?_) (fun b₁ b₂ hb₁ hb₂ ↦ ?_)
        · rw [mul_smul_comm]
          exact Submodule.smul_mem_smul hr trivial
        · rw [mul_add]
          exact Submodule.add_mem _ hb₁ hb₂
      simpa using hmul 1 h1
    have hNtop : (⊤ : Submodule R A) ≤ N :=
      Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]) htop
    have h1N : (1 : A) ∈ Ideal.span ({AdjoinRoot.mk p₁ p₂} : Set A) := hNtop trivial
    rw [Ideal.mem_span_singleton] at h1N
    obtain ⟨w, hw⟩ := h1N
    obtain ⟨v₀, rfl⟩ := AdjoinRoot.mk_surjective w
    have hker : AdjoinRoot.mk p₁ (1 - v₀ * p₂) = 0 := by
      rw [map_sub, map_one, map_mul, mul_comm, ← hw, sub_self]
    rw [AdjoinRoot.mk_eq_zero] at hker
    obtain ⟨u₀, hu₀⟩ := hker
    refine ⟨u₀, v₀, ?_⟩
    have : p₁ * u₀ + v₀ * p₂ = 1 := by rw [← hu₀]; ring
    simpa [mul_comm u₀ p₁] using this

private lemma exists_idempotent_lift {R S : Type u} [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] (x : S)
    (hx : x * x - x ∈ (maximalIdeal R).map (algebraMap R S)) :
    ∃ e : S, IsIdempotentElem e ∧ e - x ∈ (maximalIdeal R).map (algebraMap R S) := by
  let I : Ideal S := (maximalIdeal R).map (algebraMap R S)
  let κ := (maximalIdeal R).ResidueField
  obtain ⟨p, hpm, hpx⟩ := Algebra.IsIntegral.isIntegral (R := R) x
  have hpx' : aeval x p = 0 := by rwa [Polynomial.aeval_def]
  set pb := p.map (algebraMap R κ) with hpbdef
  set k := pb.rootMultiplicity 0 with hkdef
  set g := pb /ₘ (X - C 0) ^ k with hgdef
  have hXC : (X - C (0 : κ)) = X := by rw [map_zero, sub_zero]
  have hsplit : X ^ k * g = pb := by
    have := pb.pow_mul_divByMonic_rootMultiplicity_eq 0
    rw [← hgdef, hXC] at this
    exact this
  have hgbm : g.Monic := (monic_X_pow k).of_mul_monic_left (by rw [hsplit]; exact hpm.map _)
  have hgb0 : g.eval 0 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 0 (hpm.map _).ne_zero
  by_cases hk : k = 0
  · -- `p.eval 0` is a unit in `R`, so `1 - x ∈ I` and `e = 1` lifts `x`.
    have hp0u : IsUnit (p.eval 0) := by
      by_contra hnu
      have hmem : p.eval 0 ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hnu
      have h0 : pb.eval 0 = 0 := by
        have := eval_map_apply (p := p) (algebraMap R κ) 0
        rw [map_zero] at this
        rw [hpbdef, this, Ideal.algebraMap_residueField_eq_zero.mpr hmem]
      rw [← hsplit, hk, pow_zero, one_mul] at h0
      exact hgb0 h0
    obtain ⟨q, hq⟩ : (X : R[X]) ∣ p - C (p.eval 0) := by
      rw [X_dvd_iff]
      simp [coeff_zero_eq_eval_zero]
    have hpeq : C (p.eval 0) + X * q = p := by rw [← hq]; ring
    have hev := congrArg (aeval x) hpeq
    rw [map_add, aeval_C, map_mul, aeval_X, hpx'] at hev
    have h1x : algebraMap R S (p.eval 0) * (1 - x) ∈ I := by
      have : algebraMap R S (p.eval 0) * (1 - x) = aeval x q * (x * x - x) := by
        have hax : algebraMap R S (p.eval 0) = -(x * aeval x q) := eq_neg_of_add_eq_zero_left hev
        rw [hax]
        ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hx
    have h1x' : 1 - x ∈ I := by
      obtain ⟨u, hu⟩ := hp0u
      have : 1 - x = algebraMap R S ↑u⁻¹ * (algebraMap R S (p.eval 0) * (1 - x)) := by
        rw [← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ h1x
    exact ⟨1, IsIdempotentElem.one, h1x'⟩
  · -- `k ≥ 1`: lift the coprime factorization `pb = X ^ k * g` to `R[X]`.
    have hco : IsCoprime ((X : κ[X]) ^ k) g := isCoprime_X_pow_of_eval_zero_ne_zero g hgb0 k
    obtain ⟨p₁, p₂, hp₁m, hp₂m, hpe, hr₁, hr₂⟩ :=
      exists_monic_mul_of_map_eq_mul hpm (monic_X_pow k) hgbm hsplit.symm hco
    have hcoR : IsCoprime p₁ p₂ :=
      isCoprime_of_isCoprime_map_residueField hp₁m (by rw [hr₁, hr₂]; exact hco)
    obtain ⟨u, v, huv⟩ := hcoR
    let e : S := aeval x (u * p₁)
    have h1e : 1 - e = aeval x (v * p₂) := by
      have h := congrArg (aeval x) huv
      rw [map_add, map_one] at h
      exact (eq_sub_of_add_eq' h).symm
    have hidem : IsIdempotentElem e := by
      have hprod : e * (1 - e) = 0 := by
        rw [h1e]
        change aeval x (u * p₁) * aeval x (v * p₂) = 0
        rw [← map_mul, show u * p₁ * (v * p₂) = u * v * (p₁ * p₂) by ring, ← hpe, map_mul,
          hpx', mul_zero]
      exact sub_eq_zero.mp (by rw [show e * e - e = -(e * (1 - e)) by ring, hprod, neg_zero])
    refine ⟨e, hidem, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    let mk := Ideal.Quotient.mk I
    have hxidem : mk x * mk x = mk x := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    have hxpow : mk x ^ k = mk x := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [hk']
      clear hk hk'
      induction k' with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, hxidem]
    have hp₁x : mk (aeval x p₁) = mk x := by
      have hdiff : aeval x (p₁ - X ^ k) ∈ I := by
        refine aeval_mem_ideal_map_of_coeff_mem (maximalIdeal R) _ (fun n ↦ ?_) x
        rw [← Ideal.algebraMap_residueField_eq_zero, ← coeff_map, Polynomial.map_sub, hr₁,
          Polynomial.map_pow, map_X, sub_self, coeff_zero]
      rw [← hxpow, ← map_pow]
      have : mk (aeval x p₁) - mk (x ^ k) = 0 := by
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        simpa [map_sub, map_pow, aeval_X] using hdiff
      exact sub_eq_zero.mp this
    have h1 : mk e * (1 - mk x) = 0 := by
      change mk (aeval x (u * p₁)) * (1 - mk x) = 0
      rw [map_mul, map_mul, hp₁x, mul_assoc, mul_sub, mul_one, hxidem, sub_self, mul_zero]
    have h2 : (1 - mk e) * mk x = 0 := by
      have h1e' : 1 - mk e = mk (aeval x (v * p₂)) := by rw [← map_one mk, ← map_sub, h1e]
      rw [h1e', ← hp₁x, ← map_mul, ← map_mul,
        show v * p₂ * p₁ = v * (p₁ * p₂) by ring, ← hpe, map_mul, hpx', mul_zero, map_zero]
    calc mk e = mk e * mk x + mk e * (1 - mk x) := by ring
      _ = mk e * mk x := by rw [h1, add_zero]
      _ = mk x - (1 - mk e) * mk x := by ring
      _ = mk x := by rw [h2, sub_zero]

private lemma exists_nontrivial_idempotent_of_not_isLocalRing {κ A : Type*} [Field κ]
    [CommRing A] [Algebra κ A] [Module.Finite κ A] [Nontrivial A] (hloc : ¬ IsLocalRing A) :
    ∃ e : A, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  by_contra hall
  push Not at hall
  have hnil : ∀ a : A, ¬ IsUnit a → IsNilpotent a := by
    intro a ha
    obtain ⟨q, hqm, hqa⟩ := Algebra.IsIntegral.isIntegral (R := κ) a
    have hqa' : aeval a q = 0 := by rwa [Polynomial.aeval_def]
    set r := q.rootMultiplicity 0
    set h := q /ₘ (X - C 0) ^ r with hhdef
    have hXC : (X - C (0 : κ)) = X := by rw [map_zero, sub_zero]
    have hsplit : X ^ r * h = q := by
      have := q.pow_mul_divByMonic_rootMultiplicity_eq 0
      rw [← hhdef, hXC] at this
      exact this
    have hh0 : h.eval 0 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hqm.ne_zero
    obtain ⟨u, v, huv⟩ := isCoprime_X_pow_of_eval_zero_ne_zero h hh0 r
    let e : A := aeval a (u * X ^ r)
    have h1e : 1 - e = aeval a (v * h) := by
      have h' := congrArg (aeval a) huv
      rw [map_add, map_one] at h'
      exact (eq_sub_of_add_eq' h').symm
    have hidem : IsIdempotentElem e := by
      have hprod : e * (1 - e) = 0 := by
        rw [h1e]
        change aeval a (u * X ^ r) * aeval a (v * h) = 0
        rw [← map_mul, show u * X ^ r * (v * h) = u * v * (X ^ r * h) by ring, hsplit,
          map_mul, hqa', mul_zero]
      exact sub_eq_zero.mp (by rw [show e * e - e = -(e * (1 - e)) by ring, hprod, neg_zero])
    by_cases he0 : e = 0
    · refine ⟨r, ?_⟩
      have h1 : aeval a (v * h) = 1 := by rw [← h1e, he0, sub_zero]
      calc a ^ r = a ^ r * 1 := (mul_one _).symm
        _ = a ^ r * aeval a (v * h) := by rw [h1]
        _ = aeval a (v * (X ^ r * h)) := by
            rw [map_mul, map_mul, map_mul, map_pow, aeval_X]; ring
        _ = aeval a (v * q) := by rw [hsplit]
        _ = 0 := by rw [map_mul, hqa', mul_zero]
    · have he1 : e = 1 := hall e hidem he0
      rcases r with _ | r'
      · -- `r = 0`: `q = h`, so `h.eval 0 ≠ 0` gives a unit inverse for `a`.
        have hqh : q = h := by rw [← hsplit, pow_zero, one_mul]
        obtain ⟨w, hw⟩ : (X : κ[X]) ∣ h - C (h.eval 0) := by
          rw [X_dvd_iff]; simp [coeff_zero_eq_eval_zero]
        have hheq : C (h.eval 0) + X * w = h := by rw [← hw]; ring
        have hha : aeval a h = 0 := hqh ▸ hqa'
        have hev := congrArg (aeval a) hheq
        rw [map_add, aeval_C, map_mul, aeval_X, hha] at hev
        have hinv : a * (-(aeval a w * algebraMap κ A (h.eval 0)⁻¹)) = 1 := by
          have : a * aeval a w = -(algebraMap κ A (h.eval 0)) :=
            eq_neg_of_add_eq_zero_right hev
          calc a * -(aeval a w * algebraMap κ A (h.eval 0)⁻¹)
              = -(a * aeval a w) * algebraMap κ A (h.eval 0)⁻¹ := by ring
            _ = algebraMap κ A (h.eval 0) * algebraMap κ A (h.eval 0)⁻¹ := by rw [this, neg_neg]
            _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh0, map_one]
        exact False.elim (ha (IsUnit.of_mul_eq_one _ hinv))
      · have hinv : a * aeval a (u * X ^ r') = 1 := by
          have : a * aeval a (u * X ^ r') = e := by
            change a * aeval a (u * X ^ r') = aeval a (u * X ^ (r' + 1))
            rw [map_mul, map_mul, map_pow, map_pow, aeval_X, pow_succ]; ring
          rw [this, he1]
        exact False.elim (ha (IsUnit.of_mul_eq_one _ hinv))
  apply hloc
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  exact ((Commute.all a b).isNilpotent_add (hnil a ha) (hnil b hb)).not_isUnit

private lemma isLocalRing_of_isLocalRing_quotient_maximalIdeal {R S : Type u} [CommRing R]
    [IsLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (hQ : IsLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))) : IsLocalRing S := by
  let I : Ideal S := (maximalIdeal R).map (algebraMap R S)
  have hle : ∀ M : Ideal S, M.IsMaximal → I ≤ M := by
    intro M hM
    have hcomap : M.comap (algebraMap R S) = maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R S)
          Algebra.IsIntegral.isIntegral M)
    exact Ideal.map_le_iff_le_comap.mpr hcomap.ge
  have hnontriv : Nontrivial S := (Ideal.Quotient.mk I).domain_nontrivial
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal S
  refine IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀, fun M hM ↦ ?_⟩
  have hkey : ∀ J : Ideal S, J.IsMaximal →
      J = (maximalIdeal (S ⧸ I)).comap (Ideal.Quotient.mk I) := by
    intro J hJ
    have hmapne : J.map (Ideal.Quotient.mk I) ≠ ⊤ := by
      intro htop
      have hcm := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective J
      have hker : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := Ideal.mk_ker
      rw [htop, Ideal.comap_top, hker] at hcm
      exact hJ.ne_top (by rw [← sup_eq_left.mpr (hle J hJ), ← hcm])
    have hJle : J ≤ (maximalIdeal (S ⧸ I)).comap (Ideal.Quotient.mk I) :=
      le_trans Ideal.le_comap_map (Ideal.comap_mono (IsLocalRing.le_maximalIdeal hmapne))
    exact hJ.eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top) hJle
  rw [hkey M hM, hkey M₀ hM₀]

private noncomputable def algEquivProdOfIdempotent {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {e : S} (he : IsIdempotentElem e) :
    S ≃ₐ[R] (S ⧸ Ideal.span ({1 - e} : Set S)) × (S ⧸ Ideal.span ({e} : Set S)) :=
  AlgEquiv.ofBijective
    (AlgHom.prod (Ideal.Quotient.mkₐ R (Ideal.span {1 - e}))
      (Ideal.Quotient.mkₐ R (Ideal.span {e})))
    ⟨by
      intro x y hxy
      have h1 : x - y ∈ Ideal.span ({1 - e} : Set S) :=
        Ideal.Quotient.eq.mp (congrArg Prod.fst hxy)
      have h2 : x - y ∈ Ideal.span ({e} : Set S) :=
        Ideal.Quotient.eq.mp (congrArg Prod.snd hxy)
      rw [Ideal.mem_span_singleton] at h1 h2
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have he1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      have hzero : x - y = 0 := by
        have hA : (x - y) * e = 0 := by
          rw [ha, mul_assoc, mul_comm a e, ← mul_assoc, he1, zero_mul]
        have hB : (x - y) * (1 - e) = 0 := by
          rw [hb, mul_assoc, mul_comm b (1 - e), ← mul_assoc, mul_comm e (1 - e), he1, zero_mul]
        calc x - y = (x - y) * e + (x - y) * (1 - e) := by ring
          _ = 0 := by rw [hA, hB, add_zero]
      exact sub_eq_zero.mp hzero,
     by
      rintro ⟨x, y⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨x * e + y * (1 - e), Prod.ext ?_ ?_⟩
      · change Ideal.Quotient.mk _ (x * e + y * (1 - e)) = Ideal.Quotient.mk _ x
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨y - x, by ring⟩
      · change Ideal.Quotient.mk _ (x * e + y * (1 - e)) = Ideal.Quotient.mk _ y
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨x - y, by ring⟩⟩

private noncomputable abbrev residueQuotAlg {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] :
    Algebra (IsLocalRing.ResidueField R) (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
  (Ideal.Quotient.lift (maximalIdeal R)
    ((Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))).comp (algebraMap R S))
    fun r hr ↦ by
      simp only [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hr).toAlgebra

private lemma finrank_quotient_idempotent_split {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] {e : S} (he : IsIdempotentElem e)
    (he0 : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) e ≠ 0)
    (he1 : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) e ≠ 1) :
    let S₁ := S ⧸ Ideal.span ({1 - e} : Set S)
    let S₂ := S ⧸ Ideal.span ({e} : Set S)
    let _ := residueQuotAlg (R := R) (S := S)
    let _ := residueQuotAlg (R := R) (S := S₁)
    let _ := residueQuotAlg (R := R) (S := S₂)
    Module.finrank (IsLocalRing.ResidueField R)
        (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) +
      Module.finrank (IsLocalRing.ResidueField R)
        (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) =
      Module.finrank (IsLocalRing.ResidueField R)
        (S ⧸ (maximalIdeal R).map (algebraMap R S)) ∧
    0 < Module.finrank (IsLocalRing.ResidueField R)
        (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) ∧
    0 < Module.finrank (IsLocalRing.ResidueField R)
        (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) := by
  let S₁ := S ⧸ Ideal.span ({1 - e} : Set S)
  let S₂ := S ⧸ Ideal.span ({e} : Set S)
  let eProd : S ≃ₐ[R] S₁ × S₂ := algEquivProdOfIdempotent he
  let _ : Algebra (IsLocalRing.ResidueField R)
      (S ⧸ (maximalIdeal R).map (algebraMap R S)) := residueQuotAlg (R := R) (S := S)
  let _ : Algebra (IsLocalRing.ResidueField R)
      (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) := residueQuotAlg (R := R) (S := S₁)
  let _ : Algebra (IsLocalRing.ResidueField R)
      (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) := residueQuotAlg (R := R) (S := S₂)
  have : IsScalarTower R (IsLocalRing.ResidueField R)
      (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (IsLocalRing.ResidueField R)
      (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (IsLocalRing.ResidueField R)
      (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (IsLocalRing.ResidueField R)
      (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite (IsLocalRing.ResidueField R)
      (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite (IsLocalRing.ResidueField R)
      (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  let q₁ : S →ₐ[R] S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁) :=
    (Ideal.Quotient.mkₐ R _).comp (Ideal.Quotient.mkₐ R _)
  let q₂ : S →ₐ[R] S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂) :=
    (Ideal.Quotient.mkₐ R _).comp (Ideal.Quotient.mkₐ R _)
  let qProd : S ⧸ (maximalIdeal R).map (algebraMap R S) →ₐ[R]
      (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) ×
        (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) :=
    Ideal.Quotient.liftₐ _ (AlgHom.prod q₁ q₂) fun a ha ↦ by
      refine Prod.ext ?_ ?_
      · change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have : ((maximalIdeal R).map (algebraMap R S)).map
            (Ideal.Quotient.mk (Ideal.span {1 - e})) =
            (maximalIdeal R).map (algebraMap R S₁) := by
          rw [Ideal.map_map]; rfl
        rw [← this]
        exact Ideal.mem_map_of_mem _ ha
      · change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have : ((maximalIdeal R).map (algebraMap R S)).map
            (Ideal.Quotient.mk (Ideal.span {e})) =
            (maximalIdeal R).map (algebraMap R S₂) := by
          rw [Ideal.map_map]; rfl
        rw [← this]
        exact Ideal.mem_map_of_mem _ ha
  have hqProd_bij : Function.Bijective qProd := by
    constructor
    · intro a b hab
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]
      have h1 : Ideal.Quotient.mk (Ideal.span {1 - e}) (a - b) ∈
          (maximalIdeal R).map (algebraMap R S₁) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
        exact congrArg Prod.fst hab
      have h2 : Ideal.Quotient.mk (Ideal.span {e}) (a - b) ∈
          (maximalIdeal R).map (algebraMap R S₂) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
        exact congrArg Prod.snd hab
      have hm₁ : ((maximalIdeal R).map (algebraMap R S)).map
          (Ideal.Quotient.mk (Ideal.span ({1 - e} : Set S))) =
          (maximalIdeal R).map (algebraMap R S₁) := by rw [Ideal.map_map]; rfl
      have hm₂ : ((maximalIdeal R).map (algebraMap R S)).map
          (Ideal.Quotient.mk (Ideal.span ({e} : Set S))) =
          (maximalIdeal R).map (algebraMap R S₂) := by rw [Ideal.map_map]; rfl
      have h1'' : Ideal.Quotient.mk (Ideal.span ({1 - e} : Set S)) (a - b) ∈
          ((maximalIdeal R).map (algebraMap R S)).map
            (Ideal.Quotient.mk (Ideal.span ({1 - e} : Set S))) := hm₁.symm ▸ h1
      have h2'' : Ideal.Quotient.mk (Ideal.span ({e} : Set S)) (a - b) ∈
          ((maximalIdeal R).map (algebraMap R S)).map
            (Ideal.Quotient.mk (Ideal.span ({e} : Set S))) := hm₂.symm ▸ h2
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1'' h2''
      obtain ⟨m₁, hm₁_mem, hm₁_eq⟩ := h1''
      obtain ⟨m₂, hm₂_mem, hm₂_eq⟩ := h2''
      have h1' : a - b - m₁ ∈ Ideal.span ({1 - e} : Set S) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hm₁_eq, sub_self]
      have h2' : a - b - m₂ ∈ Ideal.span ({e} : Set S) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hm₂_eq, sub_self]
      rw [Ideal.mem_span_singleton] at h1' h2'
      obtain ⟨c₁, hc₁⟩ := h1'
      obtain ⟨c₂, hc₂⟩ := h2'
      have he1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      have heq : a - b = m₁ * e + m₂ * (1 - e) := by
        have hA : (a - b - m₁) * e = 0 := by
          rw [hc₁, mul_assoc, mul_comm c₁ e, ← mul_assoc, he1, zero_mul]
        have hB : (a - b - m₂) * (1 - e) = 0 := by
          rw [hc₂, mul_assoc, mul_comm c₂ (1 - e), ← mul_assoc, mul_comm e (1 - e), he1,
            zero_mul]
        calc a - b = (a - b) * e + (a - b) * (1 - e) := by ring
          _ = (m₁ * e + (a - b - m₁) * e) + (m₂ * (1 - e) + (a - b - m₂) * (1 - e)) := by
              ring
          _ = m₁ * e + m₂ * (1 - e) := by rw [hA, hB, add_zero, add_zero]
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hm₁_mem)
        (Ideal.mul_mem_right _ _ hm₂_mem)
    · rintro ⟨u₁, u₂⟩
      obtain ⟨u₁, rfl⟩ := Ideal.Quotient.mk_surjective u₁
      obtain ⟨u₂, rfl⟩ := Ideal.Quotient.mk_surjective u₂
      obtain ⟨s, hs⟩ := eProd.surjective (u₁, u₂)
      refine ⟨Ideal.Quotient.mk _ s, Prod.ext ?_ ?_⟩
      · exact congrArg (Ideal.Quotient.mk _) (congrArg Prod.fst hs)
      · exact congrArg (Ideal.Quotient.mk _) (congrArg Prod.snd hs)
  let eQ : (S ⧸ (maximalIdeal R).map (algebraMap R S)) ≃ₗ[IsLocalRing.ResidueField R]
      (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) ×
        (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) :=
    LinearEquiv.ofBijective
      { toFun := qProd
        map_add' := qProd.map_add
        map_smul' := fun r x ↦ by
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
          simp only [RingHom.id_apply, ← IsLocalRing.ResidueField.algebraMap_eq,
            algebraMap_smul]
          exact map_smul qProd r x }
      hqProd_bij
  have hQ₁_nt : Nontrivial (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁)) := by
    refine ⟨1, 0, fun h10 ↦ he0 ?_⟩
    have heq : qProd (Ideal.Quotient.mk _ e) = (1, 0) := by
      refine Prod.ext ?_ ?_
      · change Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {1 - e}) e) = 1
        rw [← map_one (Ideal.Quotient.mk _), ← map_one (Ideal.Quotient.mk _)]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-1, by ring⟩
      · change Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {e}) e) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    have h0 : qProd (Ideal.Quotient.mk _ e) = qProd 0 := by rw [heq, h10, map_zero]; rfl
    exact hqProd_bij.1 h0
  have hQ₂_nt : Nontrivial (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂)) := by
    refine ⟨1, 0, fun h10 ↦ he1 ?_⟩
    have heq : qProd (1 - Ideal.Quotient.mk _ e) = (0, 1) := by
      rw [← map_one (Ideal.Quotient.mk _), ← map_sub]
      refine Prod.ext ?_ ?_
      · change Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {1 - e}) (1 - e)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
      · change Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {e}) (1 - e)) = 1
        rw [← map_one (Ideal.Quotient.mk _), ← map_one (Ideal.Quotient.mk _)]
        congr 1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-1, by ring⟩
    have h0 : qProd (1 - Ideal.Quotient.mk _ e) = qProd 0 := by rw [heq, h10, map_zero]; rfl
    exact (sub_eq_zero.mp (hqProd_bij.1 h0)).symm
  exact ⟨by rw [← Module.finrank_prod, ← eQ.finrank_eq], Module.finrank_pos, Module.finrank_pos⟩

private noncomputable def algEquivPiSum {R ι₁ ι₂ : Type u} [CommRing R]
    (B₁ : ι₁ → Type u) (B₂ : ι₂ → Type u)
    [hR₁ : ∀ i, CommRing (B₁ i)] [hR₂ : ∀ j, CommRing (B₂ j)]
    [hA₁ : ∀ i, Algebra R (B₁ i)] [hA₂ : ∀ j, Algebra R (B₂ j)] :
    letI : ∀ k : ι₁ ⊕ ι₂, CommRing (Sum.elim B₁ B₂ k) := Sum.rec hR₁ hR₂
    letI : ∀ k : ι₁ ⊕ ι₂, Algebra R (Sum.elim B₁ B₂ k) := Sum.rec hA₁ hA₂
    ((Π i : ι₁, B₁ i) × (Π j : ι₂, B₂ j)) ≃ₐ[R] (Π k : ι₁ ⊕ ι₂, Sum.elim B₁ B₂ k) := by
  letI : ∀ k : ι₁ ⊕ ι₂, CommRing (Sum.elim B₁ B₂ k) := Sum.rec hR₁ hR₂
  letI : ∀ k : ι₁ ⊕ ι₂, Algebra R (Sum.elim B₁ B₂ k) := Sum.rec hA₁ hA₂
  exact AlgEquiv.ofBijective
    ({ toFun := fun p k ↦ Sum.casesOn k p.1 p.2
       map_one' := funext fun k ↦ by cases k <;> rfl
       map_mul' := fun _ _ ↦ funext fun k ↦ by cases k <;> rfl
       map_zero' := funext fun k ↦ by cases k <;> rfl
       map_add' := fun _ _ ↦ funext fun k ↦ by cases k <;> rfl
       commutes' := fun _ ↦ funext fun k ↦ by cases k <;> rfl } :
      ((Π i : ι₁, B₁ i) × (Π j : ι₂, B₂ j)) →ₐ[R] (Π k : ι₁ ⊕ ι₂, Sum.elim B₁ B₂ k))
    ⟨fun p q h ↦ Prod.ext (funext fun i ↦ congrFun h (Sum.inl i))
        (funext fun j ↦ congrFun h (Sum.inr j)),
     fun f ↦ ⟨(fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j)),
        funext fun k ↦ by cases k <;> rfl⟩⟩

private lemma exists_pi_isLocalRing_of_finite (R : Type u) [CommRing R] [HenselianLocalRing R] :
    ∀ (n : ℕ) (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
      (let _ := residueQuotAlg (R := R) (S := S)
       Module.finrank (IsLocalRing.ResidueField R)
         (S ⧸ (maximalIdeal R).map (algebraMap R S)) = n) →
      ∃ (ι : Type u) (_ : Fintype ι) (B : ι → Type u) (_ : ∀ i, CommRing (B i))
        (_ : ∀ i, IsLocalRing (B i)) (_ : ∀ i, Algebra R (B i))
        (_ : ∀ i, Module.Finite R (B i)),
          Nonempty (S ≃ₐ[R] (Π i, B i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro S _ _ _ hn
    let _ : Algebra (IsLocalRing.ResidueField R)
        (S ⧸ (maximalIdeal R).map (algebraMap R S)) := residueQuotAlg (R := R) (S := S)
    have : IsScalarTower R (IsLocalRing.ResidueField R)
        (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite (IsLocalRing.ResidueField R)
        (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
      Module.Finite.of_restrictScalars_finite R _ _
    by_cases hQsub : Subsingleton (S ⧸ (maximalIdeal R).map (algebraMap R S))
    · have htop : (⊤ : Submodule R S) ≤ (maximalIdeal R) • (⊤ : Submodule R S) := by
        intro s _
        have hmem : s ∈ (maximalIdeal R).map (algebraMap R S) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          exact Subsingleton.elim _ _
        refine Submodule.span_induction (fun y hy ↦ ?_) (zero_mem _)
          (fun _ _ _ _ hx hy ↦ add_mem hx hy) (fun a _ _ hx ↦ ?_) hmem
        · rcases hy with ⟨r, hr, rfl⟩
          rw [show algebraMap R S r = r • (1 : S) by rw [Algebra.smul_def, mul_one]]
          exact Submodule.smul_mem_smul hr trivial
        · refine Submodule.smul_induction_on hx
            (fun r hr b _ ↦ by
              change a * (r • b) ∈ _
              rw [mul_smul_comm]
              exact Submodule.smul_mem_smul hr trivial)
            (fun b₁ b₂ h₁ h₂ ↦ by change a * (b₁ + b₂) ∈ _; rw [mul_add]; exact add_mem h₁ h₂)
      have hbot : (⊤ : Submodule R S) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) ⊤ Module.Finite.fg_top htop
          (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
      have : Subsingleton S := subsingleton_iff_forall_eq 0 |>.mpr fun s ↦ by
        have : s ∈ (⊥ : Submodule R S) := hbot ▸ trivial
        exact this
      let _ : ∀ i : PEmpty.{u + 1}, CommRing (PEmpty.elim i) := fun i ↦ i.elim
      let _ : ∀ i : PEmpty.{u + 1}, Algebra R (PEmpty.elim i) := fun i ↦ i.elim
      let φEmpty : S →ₐ[R] (Π i : PEmpty.{u + 1}, PEmpty.elim i) :=
        { toFun := fun _ i ↦ i.elim
          map_one' := funext fun i ↦ i.elim
          map_mul' := fun _ _ ↦ funext fun i ↦ i.elim
          map_zero' := funext fun i ↦ i.elim
          map_add' := fun _ _ ↦ funext fun i ↦ i.elim
          commutes' := fun _ ↦ funext fun i ↦ i.elim }
      refine ⟨PEmpty.{u + 1}, inferInstance, PEmpty.elim, inferInstance, fun i ↦ i.elim,
        inferInstance, fun i ↦ i.elim, ⟨AlgEquiv.ofBijective φEmpty
          ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, funext fun i ↦ i.elim⟩⟩⟩⟩
    · have : Nontrivial (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
        not_subsingleton_iff_nontrivial.mp hQsub
      by_cases hloc : IsLocalRing S
      · refine ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ S, fun _ ↦ inferInstance,
          fun _ ↦ hloc, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
          ⟨AlgEquiv.ofBijective
            { toFun := fun s _ ↦ s
              map_one' := rfl
              map_mul' := fun _ _ ↦ rfl
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl
              commutes' := fun _ ↦ rfl }
            ⟨fun _ _ h ↦ congrFun h PUnit.unit, fun f ↦ ⟨f PUnit.unit, funext fun ⟨⟩ ↦ rfl⟩⟩⟩⟩
      · have hQnotloc : ¬ IsLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) := fun hQ ↦
          hloc (isLocalRing_of_isLocalRing_quotient_maximalIdeal hQ)
        obtain ⟨eb, heb_idem, heb0, heb1⟩ :=
          exists_nontrivial_idempotent_of_not_isLocalRing (κ := IsLocalRing.ResidueField R) hQnotloc
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective eb
        have hxidem : x * x - x ∈ (maximalIdeal R).map (algebraMap R S) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hx, heb_idem.eq, sub_self]
        obtain ⟨e, he, hex⟩ := exists_idempotent_lift x hxidem
        have hebar : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) e = eb := by
          rw [← hx, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact hex
        obtain ⟨hfin_sum, hpos₁, hpos₂⟩ :=
          finrank_quotient_idempotent_split he (hebar ▸ heb0) (hebar ▸ heb1)
        let S₁ := S ⧸ Ideal.span ({1 - e} : Set S)
        let S₂ := S ⧸ Ideal.span ({e} : Set S)
        have hn₁ : (let _ := residueQuotAlg (R := R) (S := S₁)
            Module.finrank (IsLocalRing.ResidueField R)
              (S₁ ⧸ (maximalIdeal R).map (algebraMap R S₁))) < n :=
          (Nat.lt_add_of_pos_right hpos₂).trans_eq (hfin_sum.trans hn)
        have hn₂ : (let _ := residueQuotAlg (R := R) (S := S₂)
            Module.finrank (IsLocalRing.ResidueField R)
              (S₂ ⧸ (maximalIdeal R).map (algebraMap R S₂))) < n :=
          (Nat.lt_add_of_pos_left hpos₁).trans_eq (hfin_sum.trans hn)
        let eProd : S ≃ₐ[R] S₁ × S₂ := algEquivProdOfIdempotent he
        obtain ⟨ι₁, _, B₁, hR₁, hL₁, hA₁, hF₁, ⟨e₁⟩⟩ := IH _ hn₁ S₁ rfl
        obtain ⟨ι₂, _, B₂, hR₂, hL₂, hA₂, hF₂, ⟨e₂⟩⟩ := IH _ hn₂ S₂ rfl
        let _ : ∀ k : ι₁ ⊕ ι₂, CommRing (Sum.elim B₁ B₂ k) := Sum.rec hR₁ hR₂
        let _ : ∀ k : ι₁ ⊕ ι₂, Algebra R (Sum.elim B₁ B₂ k) := Sum.rec hA₁ hA₂
        refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim B₁ B₂,
          Sum.rec hR₁ hR₂, Sum.rec hL₁ hL₂, Sum.rec hA₁ hA₂, Sum.rec hF₁ hF₂,
          ⟨(eProd.trans (e₁.prodCongr e₂)).trans (algEquivPiSum B₁ B₂)⟩⟩

private lemma exists_pi_factor_algHom {S K ι : Type u} [CommRing S] [Field K] [Algebra S K]
    [Finite ι] (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)]
    (φ : (Π i, B i) →ₐ[S] K) :
    ∃ (i₀ : ι) (ψ : B i₀ →ₐ[S] K), ∀ y : Π i, B i, ψ (y i₀) = φ y := by
  classical
  have := Fintype.ofFinite ι
  have hex : ∃ i₀ : ι, φ (Pi.single i₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : (1 : Π i, B i) = ∑ i : ι, Pi.single i (1 : B i) := by
      ext j
      simp [Finset.sum_apply]
    have : (1 : K) = 0 := by
      rw [← map_one φ, h1, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ hall i
    exact one_ne_zero this
  obtain ⟨i₀, hi₀⟩ := hex
  have hsingle_mul : ∀ (a b : B i₀),
      Pi.single (M := B) i₀ a * Pi.single i₀ b = Pi.single i₀ (a * b) := fun a b ↦ by
    ext j; by_cases hj : j = i₀
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  have hφ_single_one : φ (Pi.single i₀ 1) = 1 := by
    have hid : φ (Pi.single i₀ 1) * φ (Pi.single i₀ 1) = φ (Pi.single i₀ 1) := by
      rw [← map_mul, hsingle_mul, mul_one]
    exact mul_left_cancel₀ hi₀ (hid.trans (mul_one _).symm)
  have hφ_eq : ∀ y : Π i, B i, φ y = φ (Pi.single i₀ (y i₀)) := by
    intro y
    calc φ y = φ y * 1 := (mul_one _).symm
      _ = φ y * φ (Pi.single i₀ 1) := by rw [hφ_single_one]
      _ = φ (y * Pi.single i₀ 1) := (map_mul _ _ _).symm
      _ = φ (Pi.single i₀ (y i₀)) := by
          congr 1; ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
  refine ⟨i₀,
    { toFun := fun b ↦ φ (Pi.single i₀ b)
      map_one' := hφ_single_one
      map_mul' := fun a b ↦ by rw [← map_mul, hsingle_mul]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add, Pi.single_add]
      commutes' := fun s ↦ by
        change φ (Pi.single i₀ ((algebraMap S (Π i, B i) s) i₀)) = algebraMap S K s
        rw [← hφ_eq, φ.commutes s] },
    fun y ↦ (hφ_eq y).symm⟩

private lemma henselianLocalRing_of_finite_of_isLocalRing {R S : Type u} [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [IsLocalRing S] :
    HenselianLocalRing S := by
  classical
  refine HenselianLocalRing.mk fun f hf a₀ hfa₀ hf'a₀ ↦ ?_
  let T := AdjoinRoot f
  have : Module.Finite S T := Module.Finite.of_basis (AdjoinRoot.powerBasis' hf).basis
  have : Module.Free S T := Module.Free.of_basis (AdjoinRoot.powerBasis' hf).basis
  have : Module.Finite R T := Module.Finite.trans S T
  obtain ⟨ι, _, B, _, _, _, _, ⟨eR⟩⟩ := exists_pi_isLocalRing_of_finite R _ T rfl
  let algS : ∀ i, Algebra S (B i) := fun i ↦
    ((Pi.evalRingHom B i).comp (eR.toRingHom.comp (algebraMap S T))).toAlgebra
  let _ : ∀ i, Algebra S (B i) := algS
  let eS : T ≃ₐ[S] (Π i, B i) :=
    AlgEquiv.ofCommutes (e := eR.toRingEquiv) fun s ↦ funext fun i ↦ rfl
  have hfa₀_res : aeval (residue S a₀) f = 0 := by
    rw [← ResidueField.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
    exact hfa₀
  let χ : T →ₐ[S] ResidueField S :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId S _) (residue S a₀) hfa₀_res
  obtain ⟨i₀, ψ, hψφ⟩ := exists_pi_factor_algHom B (χ.comp eS.symm.toAlgHom)
  let π : T →ₐ[S] B i₀ := (Pi.evalAlgHom S B i₀).comp eS.toAlgHom
  have hψπ : ∀ t : T, ψ (π t) = χ t := fun t ↦ by
    change ψ ((eS t) i₀) = χ t
    rw [hψφ]
    change χ (eS.symm (eS t)) = χ t
    rw [eS.symm_apply_apply]
  have hψ_unit : ∀ b : B i₀, ψ b ≠ 0 → IsUnit b := by
    intro b hb
    by_contra hnu
    have hbm : b ∈ maximalIdeal (B i₀) := (mem_maximalIdeal _).mpr hnu
    have hψ_surj : Function.Surjective ψ := fun r ↦ by
      obtain ⟨s, rfl⟩ := residue_surjective r
      exact ⟨algebraMap S (B i₀) s, ψ.commutes s⟩
    have hker_max : (RingHom.ker ψ.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ψ.toRingHom hψ_surj
    rw [← IsLocalRing.eq_maximalIdeal hker_max] at hbm
    exact hb hbm
  -- `x := π (AdjoinRoot.root f)` satisfies `x - a₀ ∈ m_S · B i₀` by Taylor's formula.
  let x : B i₀ := π (AdjoinRoot.root f)
  have hfx : aeval x f = 0 := by
    have hroot : aeval (AdjoinRoot.root f) f = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change aeval (π (AdjoinRoot.root f)) f = 0
    rw [Polynomial.aeval_algHom_apply, hroot, map_zero]
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a₀) (p := f)
  have hfeq : f = C (f.eval a₀) + (X - C a₀) * q := by rw [← hq]; ring
  have hqderiv : q.eval a₀ = f.derivative.eval a₀ := by
    have hd := congrArg Polynomial.derivative hfeq
    simp only [derivative_add, derivative_C, zero_add, derivative_mul, derivative_sub,
      derivative_X, sub_zero, one_mul] at hd
    have hev := congrArg (Polynomial.eval a₀) hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  have hqx_unit : IsUnit (aeval x q) := by
    apply hψ_unit
    have hψx : ψ x = residue S a₀ := by
      rw [hψπ]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [← Polynomial.aeval_algHom_apply, hψx, ← ResidueField.algebraMap_eq,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hqderiv,
      ResidueField.algebraMap_eq, ne_eq, IsLocalRing.residue_eq_zero_iff]
    exact (mem_maximalIdeal _).not.mpr (not_not.mpr hf'a₀)
  have hx_sub : x - algebraMap S (B i₀) a₀ ∈ maximalIdeal S • (⊤ : Submodule S (B i₀)) := by
    have h0 := congrArg (aeval x) hfeq
    rw [hfx, map_add, aeval_C, map_mul, map_sub, aeval_X, aeval_C] at h0
    obtain ⟨u, hu⟩ := hqx_unit
    have heq : x - algebraMap S (B i₀) a₀ =
        -(f.eval a₀ • (↑u⁻¹ : B i₀)) := by
      have h1 : (x - algebraMap S (B i₀) a₀) * ↑u = -(algebraMap S (B i₀) (f.eval a₀)) := by
        rw [hu]
        exact eq_neg_of_add_eq_zero_right h0.symm
      calc x - algebraMap S (B i₀) a₀
          = (x - algebraMap S (B i₀) a₀) * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = -(algebraMap S (B i₀) (f.eval a₀)) * ↑u⁻¹ := by rw [h1]
        _ = -(f.eval a₀ • (↑u⁻¹ : B i₀)) := by rw [Algebra.smul_def, neg_mul]
    rw [heq]
    exact Submodule.neg_mem _ (Submodule.smul_mem_smul hfa₀ trivial)
  -- Hence `S → B i₀` is surjective modulo `m_S · B i₀`, so surjective by Nakayama.
  have hπ_surj : Function.Surjective π := fun b ↦
    ⟨eS.symm (Pi.single i₀ b), by
      change (eS (eS.symm (Pi.single i₀ b))) i₀ = b
      rw [eS.apply_symm_apply, Pi.single_eq_same]⟩
  have : Module.Finite S (B i₀) := Module.Finite.of_surjective π.toLinearMap hπ_surj
  let M₀ : Submodule S (B i₀) := LinearMap.range (Algebra.linearMap S (B i₀))
  have htop : (⊤ : Submodule S (B i₀)) ≤ M₀ ⊔ (maximalIdeal S • (⊤ : Submodule S (B i₀))) := by
    have hmul : ∀ {y z : B i₀},
        y ∈ M₀ ⊔ (maximalIdeal S • (⊤ : Submodule S (B i₀))) →
        z ∈ M₀ ⊔ (maximalIdeal S • (⊤ : Submodule S (B i₀))) →
        y * z ∈ M₀ ⊔ (maximalIdeal S • (⊤ : Submodule S (B i₀))) := by
      intro y z hy hz
      rcases Submodule.mem_sup.mp hy with ⟨y₁, ⟨s₁, rfl⟩, y₂, hy₂, rfl⟩
      rcases Submodule.mem_sup.mp hz with ⟨z₁, ⟨s₂, rfl⟩, z₂, hz₂, rfl⟩
      have hsmul_mul : ∀ {w u : B i₀},
          w ∈ maximalIdeal S • (⊤ : Submodule S (B i₀)) →
          w * u ∈ maximalIdeal S • (⊤ : Submodule S (B i₀)) := fun {w u} hw ↦
        Submodule.smul_induction_on hw
          (fun r hr b _ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr trivial)
          (fun b₁ b₂ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      rw [add_mul, mul_add, mul_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.mem_sup_left ⟨s₁ * s₂, by simp [Algebra.linearMap_apply]⟩
      · exact Submodule.mem_sup_right (mul_comm (Algebra.linearMap S (B i₀) s₁) z₂ ▸ hsmul_mul hz₂)
      · exact Submodule.mem_sup_right (hsmul_mul hy₂)
      · exact Submodule.mem_sup_right (hsmul_mul hy₂)
    have hx_mem : x ∈ M₀ ⊔ (maximalIdeal S • (⊤ : Submodule S (B i₀))) := by
      have : x = algebraMap S (B i₀) a₀ + (x - algebraMap S (B i₀) a₀) := by ring
      rw [this]
      exact Submodule.add_mem_sup ⟨a₀, rfl⟩ hx_sub
    have hpow : ∀ k : ℕ, x ^ k ∈ M₀ ⊔ (maximalIdeal S • (⊤ : Submodule S (B i₀))) := by
      intro k
      induction k with
      | zero =>
        simpa using Submodule.mem_sup_left
          (⟨1, by simp [Algebra.linearMap_apply]⟩ : (1 : B i₀) ∈ M₀)
      | succ k ih => rw [pow_succ]; exact hmul ih hx_mem
    intro b _
    obtain ⟨t, rfl⟩ := hπ_surj b
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective t
    have hpt : π (AdjoinRoot.mk f p) = aeval x p := by
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_algHom_apply]
    rw [hpt, p.as_sum_support_C_mul_X_pow, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact hmul (Submodule.mem_sup_left ⟨p.coeff k, rfl⟩) (hpow k)
  have hM₀_top : (⊤ : Submodule S (B i₀)) ≤ M₀ :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]) htop
  have hsurj : Function.Surjective (Algebra.linearMap S (B i₀)) :=
    LinearMap.range_eq_top.mp (top_le_iff.mp hM₀_top)
  -- `B i₀` is a direct summand of the free `S`-module `T`, hence projective; so `S → B i₀` splits.
  let secT : B i₀ →ₗ[S] T :=
    { toFun := fun b ↦ eS.symm (Pi.single i₀ b)
      map_add' := fun a b ↦ by rw [Pi.single_add, map_add]
      map_smul' := fun s b ↦ by
        simp only [RingHom.id_apply]
        change eS.symm (Pi.single i₀ (algebraMap S (B i₀) s * b)) = s • eS.symm (Pi.single i₀ b)
        rw [← map_smul]
        congr 1
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [Algebra.smul_def]
        · simp [Pi.single_eq_of_ne hj] }
  have hsplit_π : π.toLinearMap.comp secT = LinearMap.id := by
    ext b
    change (eS (eS.symm (Pi.single i₀ b))) i₀ = b
    rw [eS.apply_symm_apply, Pi.single_eq_same]
  have : Module.Projective S (B i₀) := Module.Projective.of_split secT π.toLinearMap hsplit_π
  obtain ⟨σ, hσ⟩ :=
    Module.projective_lifting_property (Algebra.linearMap S (B i₀)) LinearMap.id hsurj
  have hσ_app : ∀ b : B i₀, algebraMap S (B i₀) (σ b) = b := fun b ↦
    LinearMap.congr_fun hσ b
  have hσ1_idem : σ 1 * σ 1 = σ 1 := by
    have : σ (algebraMap S (B i₀) (σ 1)) = σ 1 := congrArg σ (hσ_app 1)
    rwa [show algebraMap S (B i₀) (σ 1) = σ 1 • (1 : B i₀) by rw [Algebra.smul_def, mul_one],
      map_smul, smul_eq_mul] at this
  have hσ1_ne0 : σ 1 ≠ 0 := by
    intro h0
    have : (1 : B i₀) = 0 := by rw [← hσ_app 1, h0, map_zero]
    exact one_ne_zero this
  have hσ1_eq1 : σ 1 = 1 := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (σ 1) with hu | hu
    · exact hu.mul_left_cancel (hσ1_idem.trans (mul_one _).symm)
    · exfalso
      have h0 : σ 1 * (1 - σ 1) = 0 := by rw [mul_sub, mul_one, hσ1_idem, sub_self]
      exact hσ1_ne0 (hu.mul_left_eq_zero.mp h0)
  have hinj : Function.Injective (Algebra.ofId S (B i₀)) := by
    intro s₁ s₂ hs
    have h1 : ∀ s : S, σ (algebraMap S (B i₀) s) = s := fun s ↦ by
      rw [show algebraMap S (B i₀) s = s • (1 : B i₀) by rw [Algebra.smul_def, mul_one],
        map_smul, hσ1_eq1, smul_eq_mul, mul_one]
    rw [← h1 s₁, ← h1 s₂]
    exact congrArg σ hs
  let iso : B i₀ ≃ₐ[S] S := (AlgEquiv.ofBijective (Algebra.ofId S (B i₀)) ⟨hinj, hsurj⟩).symm
  refine ⟨iso x, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def, ← Polynomial.coe_aeval_eq_eval,
      show aeval (iso x) f = iso (aeval x f) from Polynomial.aeval_algHom_apply iso x f,
      hfx, map_zero]
  · rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    have h1 : ψ (algebraMap S (B i₀) (iso x)) = residue S (iso x) := ψ.commutes (iso x)
    have h2 : algebraMap S (B i₀) (iso x) = x := iso.symm_apply_apply x
    rw [← h1, h2, hψπ]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

variable (R : Type u) [CommRing R] [HenselianLocalRing R]
variable (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]

/-- A finite algebra over a Henselian local ring is, as a ring, a finite product of
Henselian local rings, each finite over the base.

[Stacks 04GH (1)](https://stacks.math.columbia.edu/tag/04GH). -/
theorem exists_pi_of_finite :
    ∃ (ι : Type u) (_ : Fintype ι) (B : ι → Type u) (_ : ∀ i, CommRing (B i))
      (_ : ∀ i, IsLocalRing (B i)) (_ : ∀ i, HenselianLocalRing (B i))
      (_ : ∀ i, Algebra R (B i)) (_ : ∀ i, Module.Finite R (B i)),
        Nonempty (S ≃ₐ[R] (Π i, B i)) := by
  obtain ⟨ι, _, B, _, _, _, _, h⟩ := exists_pi_isLocalRing_of_finite R _ S rfl
  exact ⟨ι, inferInstance, B, inferInstance, inferInstance,
    fun i ↦ henselianLocalRing_of_finite_of_isLocalRing (R := R) (S := B i),
    inferInstance, inferInstance, h⟩

end PiOfFinite

end HenselianLocalRing
