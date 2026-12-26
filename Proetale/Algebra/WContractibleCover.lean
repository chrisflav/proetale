/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Proetale.Algebra.ZariskizationCover
import Proetale.Mathlib.RingTheory.Etale.Prod

/-!
# Henselian homomorphisms into products of fields and `WContractibleCover`

For any Henselian homomorphism `π : H →+* ∏_{i : I} K_i` into a product of fields, we prove that
`(H, jacobson ⊥)` is a Henselian pair and every localization `Hₘ` is a Henselian local ring.
When each `K_i` is algebraically closed, `H` is w-strictly local and every faithfully flat
ind-étale `H`-algebra admits a retraction.

Specializing to `HenselizationAlong CommRingCat.etale R (∏_{p ∈ Spec R} κ(p)̄)` yields the
ind-étale faithfully flat w-contractible cover `HenselizationAlong.WContractibleCover R`.
We also record the local characterization
`IsStrictlyHenselianLocalRing.iff_isHenselian_algebraicClosure`.
-/

universe u

open CategoryTheory Limits PrimeSpectrum

noncomputable section

/-! ## Section 5: Henselian homomorphisms into a product of fields & W-contractible cover -/

namespace RingHom.IsHenselian

section ProductOfFields

variable {H : Type u} [CommRing H] {I : Type u} {K : I → Type u} [∀ i, Field (K i)]
variable {π : H →+* ∀ i, K i}

/-- For any Henselian homomorphism `π : H →+* ∏ K_i` into a product of fields,
`(H, Ideal.jacobson ⊥)` is a Henselian pair. -/
theorem henselianRing_jacobson (hπ : π.IsHenselian) :
    HenselianRing H (Ideal.jacobson (⊥ : Ideal H)) := by
  rw [hπ.isZariskian.jacobson_eq_ker]
  exact hπ.henselianRing_ker

private lemma exists_monic_map_eq_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Surjective φ) {p : Polynomial S} (hp : p.Monic) :
    ∃ f : Polynomial R, f.Monic ∧ f.natDegree = p.natDegree ∧ f.map φ = p := by
  classical
  let coeffLift (k : ℕ) : R :=
    if k = p.natDegree then 1
    else if k < p.natDegree then (hφ (p.coeff k)).choose
    else 0
  let f : Polynomial R := ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (coeffLift k)
  have hf_map : f.map φ = p := by
    ext k
    simp only [f, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range, coeffLift]
    split_ifs with hk1 hk2 hk3
    · rw [hk2, map_one, hp.coeff_natDegree]
    · exact (hφ (p.coeff k)).choose_spec
    · omega
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hf_deg : f.natDegree = p.natDegree := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · rw [← hf_map]; exact Polynomial.natDegree_map_le
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, ↓reduceIte, coeffLift]
  exact ⟨f, hf_monic, hf_deg, hf_map⟩

/-- For any Henselian homomorphism `π : H →+* ∏ K_i` into a product of fields and every maximal
ideal `m` of `H`, the localization `Hₘ` is a Henselian local ring. -/
theorem henselianLocalRing_localization (hπ : π.IsHenselian)
    (m : Ideal H) [m.IsMaximal] :
    HenselianLocalRing (Localization.AtPrime m) := by
  classical
  have : Nontrivial H :=
    ⟨⟨0, 1, fun h ↦ ‹m.IsMaximal›.ne_top
      (Ideal.eq_top_of_isUnit_mem m (h ▸ m.zero_mem) isUnit_one)⟩⟩
  have : HenselianRing H (Ideal.jacobson (⊥ : Ideal H)) := hπ.henselianRing_jacobson
  refine HenselianLocalRing.mk fun p hp_monic a₀ ha₀_mem ha₀_unit ↦ ?_
  by_cases hdeg : p.natDegree = 0
  · exfalso
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hdeg
    rw [hp1, Polynomial.eval_one] at ha₀_mem
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ ha₀_mem isUnit_one)
  have hsurj : Function.Surjective (algebraMap H (Localization.AtPrime m)) :=
    hπ.isZariskian.surjective_algebraMap_localization_atPrime m
  obtain ⟨b₀, hb₀⟩ := hsurj a₀
  obtain ⟨f, hf_monic, hf_deg, hf_map⟩ := exists_monic_map_eq_of_surjective hsurj hp_monic
  have hfb₀ : f.eval b₀ ∈ m := by
    have h1 : algebraMap H (Localization.AtPrime m) (f.eval b₀) = p.eval a₀ := by
      rw [← hb₀, ← hf_map, Polynomial.eval_map_apply]
    have h2 : algebraMap H (Localization.AtPrime m) (f.eval b₀) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime m) := h1 ▸ ha₀_mem
    rwa [← Localization.AtPrime.under_maximalIdeal (I := m), Ideal.mem_comap]
  have hf'b₀ : f.derivative.eval b₀ ∉ m := by
    have h1 : algebraMap H (Localization.AtPrime m) (f.derivative.eval b₀) =
        p.derivative.eval a₀ := by
      rw [← hb₀, ← hf_map, Polynomial.derivative_map, Polynomial.eval_map_apply]
    intro hmem
    have h2 : p.derivative.eval a₀ ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
      rw [← h1]
      rwa [← Localization.AtPrime.under_maximalIdeal (I := m), Ideal.mem_comap] at hmem
    exact IsLocalRing.notMem_maximalIdeal.mpr ha₀_unit h2
  obtain ⟨e₁, he₁_idem, he₁_span, hker₁⟩ :=
    hπ.isZariskian.exists_idempotent_mul_mem_jacobson (f.eval b₀)
  obtain ⟨e', he'_idem, he'_span, hker'⟩ :=
    hπ.isZariskian.exists_idempotent_mul_mem_jacobson (f.derivative.eval b₀)
  have he₁_mem : e₁ ∈ m := (RingHom.IsZariskian.mem_maximal_iff_idempotent he₁_span hker₁).mp hfb₀
  have he'_not : e' ∉ m :=
    mt (RingHom.IsZariskian.mem_maximal_iff_idempotent he'_span hker').mpr hf'b₀
  let e₂ : H := e' * (1 - e₁)
  have he₂_idem : IsIdempotentElem e₂ := he'_idem.mul he₁_idem.one_sub
  have he₂_not : e₂ ∉ m := by
    intro h
    have h1e₁ : 1 - e₁ ∉ m := fun h1 ↦
      ‹m.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem h1 he₁_mem)
        isUnit_one)
    exact (‹m.IsMaximal›.isPrime.mem_or_mem h).elim he'_not h1e₁
  let g : Polynomial H :=
    (Polynomial.X - Polynomial.C b₀) *
      (Polynomial.X - Polynomial.C b₀ + 1) ^ (p.natDegree - 1)
  have hg_monic : g.Monic :=
    (Polynomial.monic_X_sub_C b₀).mul ((Polynomial.monic_X_sub_C b₀).add_of_left
      (by
        rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]
        exact WithBot.coe_lt_coe.mpr zero_lt_one) |>.pow _)
  have hg_deg : g.natDegree = p.natDegree := by
    have hlin : (Polynomial.X - Polynomial.C b₀ + 1 : Polynomial H).Monic :=
      (Polynomial.monic_X_sub_C b₀).add_of_left
        (by rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]
            exact WithBot.coe_lt_coe.mpr zero_lt_one)
    have hlin_deg : (Polynomial.X - Polynomial.C b₀ + 1 : Polynomial H).natDegree = 1 := by
      have hsub : Polynomial.X - Polynomial.C b₀ + 1 = Polynomial.X - Polynomial.C (b₀ - 1) := by
        rw [map_sub, map_one]; ring
      rw [hsub, Polynomial.natDegree_X_sub_C]
    rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C b₀) (hlin.pow _),
      Polynomial.natDegree_X_sub_C, hlin.natDegree_pow, hlin_deg, mul_one]
    omega
  have hg_eval : g.eval b₀ = 0 := by simp [g]
  have hg'_eval : g.derivative.eval b₀ = 1 := by
    simp [g, Polynomial.derivative_mul]
  let ftilde : Polynomial H := Polynomial.C e₂ * f + Polynomial.C (1 - e₂) * g
  have hftilde_monic : ftilde.Monic := by
    have hle : ftilde.natDegree ≤ p.natDegree := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hf_deg.le
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hg_deg.le
    have hcoeff : ftilde.coeff p.natDegree = 1 := by
      simp only [ftilde, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        show f.coeff p.natDegree = 1 from hf_deg ▸ hf_monic.coeff_natDegree,
        show g.coeff p.natDegree = 1 from hg_deg ▸ hg_monic.coeff_natDegree,
        mul_one, add_sub_cancel]
    have hdeg_eq : ftilde.natDegree = p.natDegree :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff]
  have hftilde_eval : ftilde.eval b₀ ∈ Ideal.jacobson (⊥ : Ideal H) := by
    simp only [ftilde, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hg_eval,
      mul_zero, add_zero, e₂, mul_assoc]
    exact Ideal.mul_mem_left _ e' hker₁
  have hftilde'_unit : IsUnit (ftilde.derivative.eval b₀) := by
    have h1 : ftilde.derivative.eval b₀ = e₂ * f.derivative.eval b₀ + (1 - e₂) := by
      simp [ftilde, Polynomial.derivative_add, hg'_eval]
    rw [h1]
    rw [Ideal.mem_span_singleton] at he'_span
    obtain ⟨c, hce'⟩ := he'_span
    have hmul : (e₂ * f.derivative.eval b₀ + (1 - e₂)) * (e₂ * c + (1 - e₂)) = 1 := by
      have h2 : e₂ * f.derivative.eval b₀ * (e₂ * c) = e₂ := by
        have he₂e' : e₂ * e' = e₂ := by
          dsimp only [e₂]; rw [mul_right_comm, he'_idem.eq]
        calc e₂ * f.derivative.eval b₀ * (e₂ * c)
            = (e₂ * e₂) * (f.derivative.eval b₀ * c) := by ring
          _ = e₂ * e' := by rw [he₂_idem.eq, ← hce']
          _ = e₂ := he₂e'
      have h0 : e₂ * (1 - e₂) = 0 := by rw [mul_sub, mul_one, he₂_idem.eq, sub_self]
      have h12 : (1 - e₂) * (1 - e₂) = 1 - e₂ := he₂_idem.one_sub.eq
      calc (e₂ * f.derivative.eval b₀ + (1 - e₂)) * (e₂ * c + (1 - e₂))
          = e₂ * f.derivative.eval b₀ * (e₂ * c) +
              (e₂ * (1 - e₂)) * (f.derivative.eval b₀ + c) + (1 - e₂) * (1 - e₂) := by ring
        _ = e₂ + 0 + (1 - e₂) := by rw [h2, h0, zero_mul, h12]
        _ = 1 := by ring
    exact ⟨⟨_, e₂ * c + (1 - e₂), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  obtain ⟨a, ha_root, ha_diff⟩ :=
    HenselianRing.is_henselian ftilde hftilde_monic b₀ hftilde_eval
      (hftilde'_unit.map (Ideal.Quotient.mk _))
  refine ⟨algebraMap H (Localization.AtPrime m) a, ?_, ?_⟩
  · have he₂_one : algebraMap H (Localization.AtPrime m) e₂ = 1 := by
      rw [← map_one (algebraMap H (Localization.AtPrime m)),
        IsLocalization.eq_iff_exists m.primeCompl]
      exact ⟨⟨e₂, he₂_not⟩, by change e₂ * e₂ = e₂ * 1; rw [he₂_idem.eq, mul_one]⟩
    have hmap_eq : ftilde.map (algebraMap H (Localization.AtPrime m)) = p := by
      rw [← hf_map]
      simp [ftilde, he₂_one]
    rw [Polynomial.IsRoot.def, ← hmap_eq, Polynomial.eval_map_apply,
      Polynomial.IsRoot.def.mp ha_root, map_zero]
  · rw [← hb₀, ← map_sub]
    have hmem : a - b₀ ∈ m := RingHom.IsZariskian.mem_maximal_of_mem_jacobson_bot ha_diff
    rwa [← Localization.AtPrime.under_maximalIdeal (I := m), Ideal.mem_comap] at hmem

end ProductOfFields

section ProductOfAlgClosed

variable {H : Type u} [CommRing H] {I : Type u} {K : I → Type u}
  [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
variable {π : H →+* ∀ i, K i}

/-- **Direct retraction property**: if `π : H →+* ∏ K_i` is Henselian into a product of
algebraically closed fields, then EVERY faithfully flat ind-étale `H`-algebra `D` admits a
retraction `D →+* H`. -/
theorem exists_retraction_of_indEtale_faithfullyFlat (hπ : π.IsHenselian)
    (D : Type u) [CommRing D] [Algebra H D]
    [Algebra.IndEtale H D] [Module.FaithfullyFlat H D] :
    ∃ f : D →+* H, f.comp (algebraMap H D) = RingHom.id H := by
  classical
  have hcoord : ∀ i : I, ∃ vi : D →+* K i,
      vi.comp (algebraMap H D) = (Pi.evalRingHom K i).comp π := by
    intro i
    let πi : H →+* K i := (Pi.evalRingHom K i).comp π
    set p : PrimeSpectrum H := ⟨RingHom.ker πi, RingHom.ker_isPrime πi⟩
    have : p.asIdeal.IsPrime := p.isPrime
    obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := D) p
    have hlo : q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
    let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
    have : Algebra.IsSeparable p.asIdeal.ResidueField q.asIdeal.ResidueField :=
      Algebra.IndEtale.isSeparable_residueField H D p.asIdeal q.asIdeal
    have : Algebra.IsAlgebraic p.asIdeal.ResidueField q.asIdeal.ResidueField := inferInstance
    let ιp : p.asIdeal.ResidueField →+* K i :=
      Ideal.ResidueField.lift p.asIdeal πi (fun _ h ↦ h) (fun _ h ↦ isUnit_iff_ne_zero.mpr h)
    let : Algebra p.asIdeal.ResidueField (K i) := ιp.toAlgebra
    let ιq : q.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField] K i := IsAlgClosed.lift
    refine ⟨ιq.toRingHom.comp (algebraMap D q.asIdeal.ResidueField), ?_⟩
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass]
    have hcomm : algebraMap D q.asIdeal.ResidueField (algebraMap H D x) =
        algebraMap p.asIdeal.ResidueField q.asIdeal.ResidueField
          (algebraMap H p.asIdeal.ResidueField x) :=
      ((IsScalarTower.algebraMap_apply H p.asIdeal.ResidueField q.asIdeal.ResidueField x).symm.trans
        (IsScalarTower.algebraMap_apply H D q.asIdeal.ResidueField x)).symm
    rw [hcomm, ιq.commutes]
    change ιp (algebraMap H p.asIdeal.ResidueField x) = πi x
    exact Ideal.ResidueField.lift_algebraMap p.asIdeal πi _ _ x
  let v : D →+* (∀ i, K i) := RingHom.pi (fun i ↦ (hcoord i).choose)
  have hv : v.comp (algebraMap H D) = π := by
    ext x i
    exact RingHom.congr_fun (hcoord i).choose_spec x
  have hD : MorphismProperty.ind.{u} CommRingCat.etale.{u}
      (CommRingCat.ofHom (algebraMap H D)) := by
    rwa [← RingHom.IndEtale.iff_ind_etale, RingHom.IndEtale.algebraMap_iff]
  obtain ⟨f, ⟨hf1, -⟩, -⟩ := hπ.existsUnique_retraction_of_ind (algebraMap H D) hD v hv
  exact ⟨f, hf1⟩

private noncomputable def residueFieldEquivQuotient (hπ : π.IsZariskian)
    (m : Ideal H) [m.IsMaximal] :
    (H ⧸ m) ≃+* IsLocalRing.ResidueField (Localization.AtPrime m) :=
  (Ideal.quotEquivOfEq
    (Localization.AtPrime.under_maximalIdeal (I := m)).symm).trans
    (RingEquiv.ofBijective _ (by
      have hsurj : Function.Surjective
          (Ideal.Quotient.lift ((IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap
              (algebraMap H (Localization.AtPrime m)))
            ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Localization.AtPrime m))).comp
              (algebraMap H (Localization.AtPrime m)))
            (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr h)) := by
        intro y
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := hπ.surjective_algebraMap_localization_atPrime m z
        exact ⟨Ideal.Quotient.mk _ a, rfl⟩
      have : ((IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap
          (algebraMap H (Localization.AtPrime m))).IsMaximal := by
        rw [← Ideal.under_def, Localization.AtPrime.under_maximalIdeal]
        exact ‹m.IsMaximal›
      let : Field (H ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap
          (algebraMap H (Localization.AtPrime m))) := Ideal.Quotient.field _
      refine ⟨RingHom.injective _, hsurj⟩))

/-- For any Henselian homomorphism `π : H →+* ∏ K_i` into a product of algebraically closed
fields and every maximal ideal `m` of `H`, the residue field of `Hₘ` is separably closed. -/
theorem isSepClosed_residueField_localization (hπ : π.IsHenselian)
    (m : Ideal H) [m.IsMaximal] :
    IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime m)) := by
  classical
  let : Field (H ⧸ m) := Ideal.Quotient.field m
  suffices h : IsSepClosed (H ⧸ m) from
    IsSepClosed.of_ringEquiv (residueFieldEquivQuotient hπ.isZariskian m)
  refine IsSepClosed.of_exists_root (H ⧸ m) fun p hp_monic hp_irr hp_sep ↦ ?_
  have hp_pos : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp_irr)
  obtain ⟨f, hf_monic, hf_deg, hf_map⟩ :=
    exists_monic_map_eq_of_surjective (Ideal.Quotient.mk_surjective (I := m)) hp_monic
  obtain ⟨u₀, v₀, huv₀⟩ := hp_sep
  obtain ⟨u, hu⟩ := Polynomial.map_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective u₀
  obtain ⟨v, hv⟩ := Polynomial.map_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective v₀
  let r : Polynomial H := u * f + v * f.derivative - 1
  have hr_mem : ∀ k, r.coeff k ∈ m := by
    intro k
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
    have hrmap : r.map (Ideal.Quotient.mk m) = 0 := by
      simp only [r, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one]
      rw [← Polynomial.derivative_map, hu, hv, hf_map, huv₀, sub_self]
    rw [hrmap, Polynomial.coeff_zero]
  let N := r.natDegree + 1
  let eCoeff (k : Fin N) : H :=
    (hπ.isZariskian.exists_idempotent_mul_mem_jacobson (r.coeff k.val)).choose
  have heCoeff_spec (k : Fin N) :=
    (hπ.isZariskian.exists_idempotent_mul_mem_jacobson (r.coeff k.val)).choose_spec
  let e₂ : H := ∏ k : Fin N, (1 - eCoeff k)
  have he₂_idem : IsIdempotentElem e₂ := by
    have : ∀ (s : Finset (Fin N)), IsIdempotentElem (∏ k ∈ s, (1 - eCoeff k)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [IsIdempotentElem]
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        exact (heCoeff_spec a).1.one_sub.mul ih
    exact this Finset.univ
  have he₂_not : e₂ ∉ m := by
    intro hmem
    obtain ⟨k, -, hk⟩ := ‹m.IsMaximal›.isPrime.prod_mem_iff.mp hmem
    have hek : eCoeff k ∈ m :=
      (RingHom.IsZariskian.mem_maximal_iff_idempotent
        (heCoeff_spec k).2.1 (heCoeff_spec k).2.2).mp (hr_mem k.val)
    exact ‹m.IsMaximal›.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem hk hek) isUnit_one)
  have hroot_coord : ∀ i : I, π e₂ i ≠ 0 →
      ∃ α : K i, Polynomial.eval α (f.map ((Pi.evalRingHom K i).comp π)) = 0 ∧
        Polynomial.eval α (f.derivative.map ((Pi.evalRingHom K i).comp π)) ≠ 0 := by
    intro i hi
    let πi : H →+* K i := (Pi.evalRingHom K i).comp π
    have hrmap : r.map πi = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hk : k < N
      · have hprod : e₂ * r.coeff k ∈ Ideal.jacobson (⊥ : Ideal H) := by
          have hdvd : (1 - eCoeff ⟨k, hk⟩) ∣ e₂ :=
            Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin N))
          obtain ⟨d, hd⟩ := hdvd
          rw [hd, mul_right_comm]
          exact Ideal.mul_mem_right d _ (heCoeff_spec ⟨k, hk⟩).2.2
        have hker0 : π (e₂ * r.coeff k) = 0 :=
          RingHom.mem_ker.mp (hπ.isZariskian.jacobson_eq_ker ▸ hprod)
        have h0 : π e₂ i * πi (r.coeff k) = 0 := by
          simpa [πi, map_mul] using congrFun hker0 i
        exact (mul_eq_zero.mp h0).resolve_left hi
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hcop : IsCoprime (f.map πi) (f.map πi).derivative := by
      refine ⟨u.map πi, v.map πi, ?_⟩
      have h1 : (u * f + v * f.derivative - 1).map πi = 0 := hrmap
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        ← Polynomial.derivative_map, sub_eq_zero] at h1
      exact h1
    have hfi_monic : (f.map πi).Monic := hf_monic.map πi
    have hfi_deg : (f.map πi).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hfi_monic.ne_zero, hf_monic.natDegree_map πi, hf_deg]
      exact_mod_cast Nat.ne_of_gt hp_pos
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map πi) hfi_deg
    refine ⟨α, hα, fun hα' ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := hcop
    have h1 := congrArg (Polynomial.eval α) hab
    have hα'' : Polynomial.eval α (f.derivative.map πi) = 0 := hα'
    rw [Polynomial.derivative_map] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.IsRoot.def.mp hα, hα'', mul_zero, add_zero] at h1
    exact zero_ne_one h1
  let B := Henselian.EtaleRootAlgebra f
  let uEt : H →+* B × H := (algebraMap H B).prod (algebraMap H H)
  have hPEt : CommRingCat.etale.{u} (CommRingCat.ofHom uEt) := by
    change (algebraMap H (B × H)).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  let vi (i : I) : B × H →+* K i :=
    if h : π e₂ i ≠ 0 then
      letI : Algebra H (K i) := ((Pi.evalRingHom K i).comp π).toAlgebra
      (Henselian.EtaleRootAlgebra.lift f (hroot_coord i h).choose
        (by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (hroot_coord i h).choose_spec.1)
        (isUnit_iff_ne_zero.mpr (by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (hroot_coord i h).choose_spec.2))).toRingHom.comp (RingHom.fst B H)
    else
      ((Pi.evalRingHom K i).comp π).comp (RingHom.snd B H)
  let vEt : B × H →+* (∀ i, K i) := RingHom.pi vi
  have hvEt : vEt.comp uEt = π := by
    ext x i
    simp only [RingHom.comp_apply, RingHom.pi_apply, vEt, uEt, RingHom.prod_apply, vi,
      Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs with h
    · let : Algebra H (K i) := ((Pi.evalRingHom K i).comp π).toAlgebra
      simp only [RingHom.comp_apply]
      exact AlgHom.commutes _ x
    · rfl
  obtain ⟨s, hs1, hs2⟩ := hπ.exists_retraction uEt hPEt vEt hvEt
  have hs10 : s (1, 0) = e₂ := by
    obtain ⟨_, _, huniq⟩ := hπ.isZariskian.existsUnique_idempotent_of_subset { i | π e₂ i ≠ 0 }
    have hidem1 : IsIdempotentElem (s (1, 0)) := by
      change s (1, 0) * s (1, 0) = s (1, 0); rw [← map_mul]; simp
    have hπ1 : ∀ i, (π e₂ i ≠ 0 → π (s (1, 0)) i = 1) ∧ (¬ π e₂ i ≠ 0 → π (s (1, 0)) i = 0) := by
      intro i
      have h1 : π (s (1, 0)) = vEt (1, 0) := RingHom.congr_fun hs2 (1, 0)
      constructor
      · intro hne
        rw [h1]
        simp only [vEt, RingHom.pi_apply, vi, dite_eq_left hne, RingHom.comp_apply]
        exact map_one _
      · intro h0
        rw [h1]
        simp only [vEt, RingHom.pi_apply, vi, dite_eq_right h0, RingHom.comp_apply,
          Pi.evalRingHom_apply]
        exact congrFun (map_zero π) i
    have hπ2 : ∀ i, (π e₂ i ≠ 0 → π e₂ i = 1) ∧ (¬ π e₂ i ≠ 0 → π e₂ i = 0) := by
      intro i
      have he_val : π e₂ i = 0 ∨ π e₂ i = 1 :=
        RingHom.IsZariskian.eq_zero_or_one_of_mul_self
          (by simpa [map_mul] using congrFun (congrArg π he₂_idem.eq) i)
      exact ⟨fun hne ↦ he_val.resolve_left hne, fun h0 ↦ not_not.mp h0⟩
    exact (huniq (s (1, 0)) ⟨hidem1, hπ1⟩).trans (huniq e₂ ⟨he₂_idem, hπ2⟩).symm
  let a : H := s (Henselian.EtaleRootAlgebra.root f, 0)
  have hfa : e₂ * f.eval a = 0 := by
    let sAlg : B × H →ₐ[H] H := { toRingHom := s, commutes' := fun x ↦ RingHom.congr_fun hs1 x }
    have hprod_eval : (1, (0 : H)) *
        Polynomial.aeval (Henselian.EtaleRootAlgebra.root f, (0 : H)) f = (0, 0) := by
      have hfst : Polynomial.aeval (Henselian.EtaleRootAlgebra.root f) f = 0 :=
        Henselian.EtaleRootAlgebra.aeval_root f
      ext
      · change 1 * (AlgHom.fst H B H (Polynomial.aeval _ f)) = 0
        rw [one_mul, ← Polynomial.aeval_algHom_apply]
        exact hfst
      · simp
    have h1 := congrArg sAlg hprod_eval
    rw [map_mul, show sAlg (0, 0) = 0 from map_zero sAlg, ← Polynomial.aeval_algHom_apply] at h1
    have h2 : Polynomial.aeval (sAlg (Henselian.EtaleRootAlgebra.root f, 0)) f = f.eval a := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        show f.map (algebraMap H H) = f from Polynomial.map_id]
      rfl
    rw [h2] at h1
    change s (1, 0) * f.eval a = 0 at h1
    rwa [hs10] at h1
  have hfa_mem : f.eval a ∈ m :=
    (‹m.IsMaximal›.isPrime.mem_or_mem (hfa ▸ m.zero_mem)).resolve_left he₂_not
  refine ⟨Ideal.Quotient.mk m a, ?_⟩
  rw [← hf_map, Polynomial.eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact hfa_mem

/-- If `π : H →+* ∏ K_i` is Henselian into a product of algebraically closed fields, then `H`
is a **w-strictly local ring**. -/
theorem isWStrictlyLocalRing (hπ : π.IsHenselian) : IsWStrictlyLocalRing H where
  wLocalSpace_primeSepectrum := hπ.isZariskian.isWLocalRing.wLocalSpace_primeSepectrum
  isStrictlyHenselianLocalRing_localization m _ :=
    haveI := hπ.henselianLocalRing_localization m
    ⟨hπ.isSepClosed_residueField_localization m⟩

end ProductOfAlgClosed

end RingHom.IsHenselian

namespace HenselizationAlong

section WContractibleCover

variable (R : Type u) [CommRing R]

/-- The generalized Henselization of `R` along `R → ∏_{p ∈ Spec R} κ(p)̄`:
the filtered colimit of all étale `R`-algebras mapping to the product of the algebraic closures
of all residue fields of `R`. This is a faithfully flat, ind-étale, w-contractible cover of `R`. -/
def WContractibleCover : Type u :=
  HenselizationAlong CommRingCat.etale.{u} R
    (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)

instance : CommRing (WContractibleCover R) :=
  inferInstanceAs (CommRing (HenselizationAlong CommRingCat.etale.{u} R _))

instance : Algebra R (WContractibleCover R) :=
  inferInstanceAs (Algebra R (HenselizationAlong CommRingCat.etale.{u} R _))

instance : Algebra.IndEtale R (WContractibleCover R) :=
  indEtale R (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)

instance : Module.FaithfullyFlat R (WContractibleCover R) := by
  refine faithfullyFlat_of_exists_comap CommRingCat.etale.{u} R
    (fun p : PrimeSpectrum R ↦ AlgebraicClosure p.asIdeal.ResidueField) le_rfl fun p ↦ ?_
  refine ⟨p, ?_⟩
  ext r
  simp only [RingHom.mem_ker, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply R p.asIdeal.ResidueField
    (AlgebraicClosure p.asIdeal.ResidueField),
    map_eq_zero_iff _ (algebraMap p.asIdeal.ResidueField _).injective]
  exact Ideal.algebraMap_residueField_eq_zero

instance : IsWStrictlyLocalRing (WContractibleCover R) :=
  (isHenselian_toBase R
    (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)).isWStrictlyLocalRing

instance :
    ExtremallyDisconnected (_root_.ConnectedComponents (PrimeSpectrum (WContractibleCover R))) :=
  extremallyDisconnected_connectedComponents CommRingCat.etale.{u} R
    (fun p : PrimeSpectrum R ↦ AlgebraicClosure p.asIdeal.ResidueField)
    CommRingCat.isLocalIso_le_etale

/-- Every faithfully flat, ind-étale algebra over `WContractibleCover R` has a retraction
(proved directly from `isHenselian_toBase`). -/
theorem WContractibleCover.exists_retraction
    (D : Type u) [CommRing D] [Algebra (WContractibleCover R) D]
    [Algebra.IndEtale (WContractibleCover R) D] [Module.FaithfullyFlat (WContractibleCover R) D] :
    ∃ f : D →+* WContractibleCover R,
      f.comp (algebraMap (WContractibleCover R) D) = RingHom.id _ := by
  let : Algebra (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D :=
    ‹Algebra (WContractibleCover R) D›
  have : Algebra.IndEtale (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D :=
    ‹Algebra.IndEtale (WContractibleCover R) D›
  have : Module.FaithfullyFlat (HenselizationAlong CommRingCat.etale.{u} R
      (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField)) D :=
    ‹Module.FaithfullyFlat (WContractibleCover R) D›
  exact (isHenselian_toBase R
    (∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField))
    |>.exists_retraction_of_indEtale_faithfullyFlat D

end WContractibleCover

end HenselizationAlong


/-- **Strictly Henselian local rings as a special case**: a local ring `R` is strictly Henselian
if and only if `algebraMap R (AlgebraicClosure (IsLocalRing.ResidueField R))` is Henselian. -/
theorem IsStrictlyHenselianLocalRing.iff_isHenselian_algebraicClosure
    (R : Type u) [CommRing R] [IsLocalRing R] :
    IsStrictlyHenselianLocalRing R ↔
      (algebraMap R (AlgebraicClosure (IsLocalRing.ResidueField R))).IsHenselian := by
  constructor
  · intro _
    have hfac : algebraMap R (AlgebraicClosure (IsLocalRing.ResidueField R)) =
        (algebraMap (IsLocalRing.ResidueField R)
          (AlgebraicClosure (IsLocalRing.ResidueField R))).comp (IsLocalRing.residue R) := by
      ext r
      exact IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) _ r
    rw [hfac]
    exact (Field.isHenselian_of_isSepClosed _).comp
      ((HenselianLocalRing.iff_isHenselian_residue R).mp inferInstance)
  · intro h
    let K := AlgebraicClosure (IsLocalRing.ResidueField R)
    let ePi : K ≃+* (PUnit.{u + 1} → K) :=
      { toFun := fun x _ ↦ x
        invFun := fun g ↦ g PUnit.unit
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ by ext ⟨⟩; rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hπ : (ePi.toRingHom.comp (algebraMap R K)).IsHenselian := h.of_ringEquiv_comp ePi
    have : IsWStrictlyLocalRing R := hπ.isWStrictlyLocalRing
    have : IsStrictlyHenselianLocalRing (Localization.AtPrime (IsLocalRing.maximalIdeal R)) :=
      IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization (IsLocalRing.maximalIdeal R)
    let eLoc : Localization.AtPrime (IsLocalRing.maximalIdeal R) ≃+* R :=
      (IsLocalization.atUnits R (IsLocalRing.maximalIdeal R).primeCompl
        (S := Localization.AtPrime (IsLocalRing.maximalIdeal R))
        (fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx)).toRingEquiv.symm
    exact IsStrictlyHenselianLocalRing.of_ringEquiv eLoc


end
