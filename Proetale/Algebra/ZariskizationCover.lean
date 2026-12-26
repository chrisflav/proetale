/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.Topology.ExtremallyDisconnected
import Proetale.Algebra.HenselizationAlong
import Proetale.Algebra.IndWeaklyEtale
import Proetale.Algebra.WLocal

/-!
# Zariskian homomorphisms into products of fields and `ZariskizationCover`

For any Zariskian homomorphism `π : H →+* ∏_{i : I} K_i` into a product of fields, we prove
`jacobson ⊥ = ker π`, unique idempotent lifting `Idem(H) ≃ Set I`, surjective localizations
`H → Hₘ`, `IsWLocalRing H`, and `ExtremallyDisconnected (ConnectedComponents (Spec H))`.

Specializing to `HenselizationAlong CommRingCat.isLocalIso R (∏_{p ∈ Spec R} κ(p))` yields the
ind-Zariski faithfully flat w-local cover `HenselizationAlong.ZariskizationCover R`.
-/

universe u

open CategoryTheory Limits PrimeSpectrum

noncomputable section

/-! ## Section 3: Zariskian ring homomorphisms into a product of fields -/

section ProductOfFields

lemma RingHom.IsZariskian.mem_maximal_of_mem_jacobson_bot {A : Type*} [CommRing A]
    {m : Ideal A} [m.IsMaximal] {x : A} (hx : x ∈ Ideal.jacobson (⊥ : Ideal A)) : x ∈ m := by
  rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hx
  exact hx (I := m) (show m.IsMaximal from inferInstance)

lemma RingHom.IsZariskian.eq_zero_or_one_of_mul_self {F : Type*} [Field F] {x : F} (h : x * x = x) :
    x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (mul_left_cancel₀ hx (by rw [h, mul_one]))


namespace RingHom.IsZariskian

variable {H : Type u} [CommRing H] {I : Type u} {K : I → Type u} [∀ i, Field (K i)]
variable {π : H →+* ∀ i, K i}

/-- For any Zariskian homomorphism `π : H →+* ∏ K_i` into a product of fields and any `f : H`,
there exists an idempotent `e : H` such that:
1. `e ∈ Ideal.span {f}` (so `f` is invertible on `eH`),
2. `∀ i, (π f i ≠ 0 → π e i = 1) ∧ (π f i = 0 → π e i = 0)`, and
3. `(1 - e) * f ∈ RingHom.ker π`. -/
theorem exists_idempotent_of_element (hπ : π.IsZariskian) (f : H) :
    ∃ e : H, IsIdempotentElem e ∧ e ∈ Ideal.span ({f} : Set H) ∧
      (∀ i, (π f i ≠ 0 → π e i = 1) ∧ (π f i = 0 → π e i = 0)) ∧
      (1 - e) * f ∈ RingHom.ker π := by
  classical
  let L₁ := Localization.Away f
  let L₂ := Localization.Away (1 - f)
  let u : H →+* L₁ × L₂ := (algebraMap H L₁).prod (algebraMap H L₂)
  have hP : CommRingCat.isLocalIso.{u} (CommRingCat.ofHom u) := by
    change u.IsLocalIso
    have : Algebra.IsStandardOpenImmersion H L₁ := ⟨f, inferInstance⟩
    have : Algebra.IsStandardOpenImmersion H L₂ := ⟨1 - f, inferInstance⟩
    exact CommRingCat.isLocalIso_prod
  let vi (i : I) : L₁ × L₂ →+* K i :=
    if h : π f i ≠ 0 then
      (IsLocalization.Away.lift f (g := (Pi.evalRingHom K i).comp π)
        (isUnit_iff_ne_zero.mpr h)).comp (RingHom.fst L₁ L₂)
    else
      (IsLocalization.Away.lift (1 - f) (g := (Pi.evalRingHom K i).comp π)
        (isUnit_iff_ne_zero.mpr (by
          rw [RingHom.comp_apply, map_sub, map_one, Pi.evalRingHom_apply, Pi.sub_apply,
            Pi.one_apply]
          change 1 - π f i ≠ 0
          rw [not_not.mp h, sub_zero]
          exact one_ne_zero))).comp (RingHom.snd L₁ L₂)
  let v : L₁ × L₂ →+* (∀ i, K i) := RingHom.pi vi
  have hv : v.comp u = π := by
    ext x i
    simp only [RingHom.comp_apply, RingHom.pi_apply, v, u, RingHom.prod_apply, vi]
    split_ifs with h
    · exact IsLocalization.Away.lift_eq f
        (g := (Pi.evalRingHom K i).comp π) (isUnit_iff_ne_zero.mpr h) x
    · exact IsLocalization.Away.lift_eq (1 - f)
        (g := (Pi.evalRingHom K i).comp π)
        (isUnit_iff_ne_zero.mpr (by
          rw [RingHom.comp_apply, map_sub, map_one, Pi.evalRingHom_apply, Pi.sub_apply,
            Pi.one_apply]
          change 1 - π f i ≠ 0
          rw [not_not.mp h, sub_zero]
          exact one_ne_zero)) x
  obtain ⟨s, hs, hvs⟩ := hπ.exists_retraction u hP v hv
  let e : H := s (1, 0)
  have he_idem : IsIdempotentElem e := by
    change s (1, 0) * s (1, 0) = s (1, 0)
    rw [← map_mul]; simp
  have he_span : e ∈ Ideal.span ({f} : Set H) := by
    have hunit : IsUnit (algebraMap H L₁ f) := IsLocalization.Away.algebraMap_isUnit f
    obtain ⟨a, ha⟩ := hunit.exists_left_inv
    have hprod : (a, (0 : L₂)) * u f = (1, 0) := by
      ext
      · simpa [u] using ha
      · simp [u]
    have hs_eq : s (a, 0) * f = e := by
      calc s (a, 0) * f = s (a, 0) * s (u f) := by
              rw [← RingHom.comp_apply, hs, RingHom.id_apply]
        _ = s ((a, 0) * u f) := (map_mul s _ _).symm
        _ = e := by rw [hprod]
    rw [Ideal.mem_span_singleton]
    exact ⟨s (a, 0), by rw [mul_comm]; exact hs_eq.symm⟩
  have hπe : ∀ i, (π f i ≠ 0 → π e i = 1) ∧ (π f i = 0 → π e i = 0) := by
    intro i
    have h1 : π e = v (1, 0) := RingHom.congr_fun hvs (1, 0)
    constructor
    · intro hne
      rw [h1]
      simp only [v, RingHom.pi_apply, vi, dite_eq_left hne, RingHom.comp_apply]
      exact map_one _
    · intro h0
      rw [h1]
      simp only [v, RingHom.pi_apply, vi, dite_eq_right (not_not.mpr h0), RingHom.comp_apply]
      exact map_zero _
  have hker : (1 - e) * f ∈ RingHom.ker π := by
    rw [RingHom.mem_ker]
    ext i
    rw [map_mul, map_sub, map_one]
    change (1 - π e i) * π f i = 0
    rcases eq_or_ne (π f i) 0 with h | h
    · rw [h, mul_zero]
    · rw [(hπe i).1 h, sub_self, zero_mul]
  exact ⟨e, he_idem, he_span, hπe, hker⟩

/-- For any Zariskian homomorphism `π : H →+* ∏ K_i` into a product of fields, the Jacobson
radical of `H` equals `ker π`. -/
theorem jacobson_eq_ker (hπ : π.IsZariskian) :
    Ideal.jacobson (⊥ : Ideal H) = RingHom.ker π := by
  refine le_antisymm ?_ hπ.ker_le_jacobson
  intro f hf
  obtain ⟨e, he_idem, he_span, -, hker⟩ := hπ.exists_idempotent_of_element f
  have he_jac : e ∈ Ideal.jacobson (⊥ : Ideal H) := by
    rw [Ideal.mem_span_singleton] at he_span
    obtain ⟨c, rfl⟩ := he_span
    exact Ideal.mul_mem_right c _ hf
  have h1e_unit : IsUnit (1 - e) := by
    have := Ring.mem_jacobson_iff.mp (Ideal.jacobson_bot (R := H) ▸ he_jac) (-1)
    simpa [sub_eq_add_neg, add_comm] using this
  have he_zero : e = 0 := by
    have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_idem.eq, sub_self]
    exact h1e_unit.mul_right_eq_zero.mp h0
  rw [he_zero, sub_zero, one_mul] at hker
  exact hker

/-- Every element `f : H` admits an idempotent `e ∈ (f)` with `(1 - e) * f ∈ jacobson ⊥`. -/
lemma exists_idempotent_mul_mem_jacobson (hπ : π.IsZariskian) (f : H) :
    ∃ e : H, IsIdempotentElem e ∧ e ∈ Ideal.span ({f} : Set H) ∧
      (1 - e) * f ∈ Ideal.jacobson (⊥ : Ideal H) := by
  obtain ⟨e, h1, h2, -, h3⟩ := hπ.exists_idempotent_of_element f
  exact ⟨e, h1, h2, hπ.jacobson_eq_ker ▸ h3⟩

/-- For any maximal ideal `m` of `H`, if `e ∈ (f)` and `(1 - e) * f ∈ jacobson ⊥`, then
`f ∈ m ↔ e ∈ m`. -/
lemma mem_maximal_iff_idempotent {m : Ideal H} [m.IsMaximal] {f e : H}
    (he_span : e ∈ Ideal.span ({f} : Set H))
    (hker : (1 - e) * f ∈ Ideal.jacobson (⊥ : Ideal H)) :
    f ∈ m ↔ e ∈ m := by
  constructor
  · intro hf
    rw [Ideal.mem_span_singleton] at he_span
    obtain ⟨c, rfl⟩ := he_span
    exact Ideal.mul_mem_right c m hf
  · intro he
    have h1e : 1 - e ∉ m := fun h ↦
      m.ne_top_iff_one.mp ‹m.IsMaximal›.ne_top (by simpa using m.add_mem h he)
    have hmem : (1 - e) * f ∈ m := mem_maximal_of_mem_jacobson_bot hker
    exact (‹m.IsMaximal›.isPrime.mem_or_mem hmem).resolve_left h1e

/-- Every prime ideal of `H` containing `Ideal.jacobson ⊥` is maximal. -/
lemma isMaximal_of_jacobson_le (hπ : π.IsZariskian) {p : Ideal H} [p.IsPrime]
    (hp : Ideal.jacobson (⊥ : Ideal H) ≤ p) : p.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨p.ne_top_iff_one.mp ‹p.IsPrime›.ne_top, fun J x hle hxp hxJ ↦ ?_⟩
  obtain ⟨e, -, he_span, -, hker⟩ := hπ.exists_idempotent_of_element x
  have hkerJ : (1 - e) * x ∈ p := hp (hπ.jacobson_eq_ker ▸ hker)
  have h1e_not : 1 - e ∉ p → x ∈ p := fun h ↦ (‹p.IsPrime›.mem_or_mem hkerJ).resolve_left h
  have h1e_mem : 1 - e ∈ p := by_contra fun h ↦ hxp (h1e_not h)
  have heJ : e ∈ J := by
    rw [Ideal.mem_span_singleton] at he_span
    obtain ⟨c, rfl⟩ := he_span
    exact Ideal.mul_mem_right c J hxJ
  have h1 : (1 - e) + e = 1 := sub_add_cancel 1 e
  rw [← h1]
  exact J.add_mem (hle h1e_mem) heJ

/-- For any maximal ideal `m` of `H`, the localization map `H → Hₘ` is surjective. -/
lemma surjective_algebraMap_localization_atPrime (hπ : π.IsZariskian)
    (m : Ideal H) [m.IsMaximal] :
    Function.Surjective (algebraMap H (Localization.AtPrime m)) := by
  intro y
  obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
  obtain ⟨e, he_idem, he_span, hker⟩ := hπ.exists_idempotent_mul_mem_jacobson s
  have he_not : e ∉ m := mt (mem_maximal_iff_idempotent he_span hker).mpr hs
  rw [Ideal.mem_span_singleton] at he_span
  obtain ⟨c, hcs⟩ := he_span
  refine ⟨a * c, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul,
    show a * c * s = a * e by rw [mul_assoc, mul_comm c s, ← hcs],
    IsLocalization.eq_iff_exists m.primeCompl]
  refine ⟨⟨e, he_not⟩, ?_⟩
  change e * (a * e) = e * a
  rw [← mul_assoc, mul_comm e a, mul_assoc, he_idem.eq, mul_comm]

/-- The closed points of `Spec H` are precisely `zeroLocus (Ideal.jacobson ⊥)`. -/
theorem zeroLocus_jacobson_eq_closedPoints (hπ : π.IsZariskian) :
    zeroLocus (Ideal.jacobson (⊥ : Ideal H) : Set H) = closedPoints (PrimeSpectrum H) := by
  ext p
  simp only [mem_zeroLocus, SetLike.coe_subset_coe, mem_closedPoints_iff,
    PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  constructor
  · intro h
    exact hπ.isMaximal_of_jacobson_le h
  · intro hmax
    have : p.asIdeal.IsMaximal := hmax
    intro x hx
    exact mem_maximal_of_mem_jacobson_bot hx

/-- If `π : H →+* ∏ K_i` is Zariskian into a product of fields, then `H` is a **w-local ring**. -/
theorem isWLocalRing (hπ : π.IsZariskian) : IsWLocalRing H := by
  refine ⟨⟨?_, ?_⟩⟩
  · intro q c₁ c₂ hc₁ hc₂ hq₁ hq₂
    have hm₁ : c₁.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal c₁).mp hc₁
    have hm₂ : c₂.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal c₂).mp hc₂
    have hle₁ : q.asIdeal ≤ c₁.asIdeal := (PrimeSpectrum.le_iff_specializes q c₁).mpr hq₁
    have hle₂ : q.asIdeal ≤ c₂.asIdeal := (PrimeSpectrum.le_iff_specializes q c₂).mpr hq₂
    ext f
    suffices ∀ (m₁ m₂ : Ideal H) [m₁.IsMaximal] [m₂.IsMaximal],
        q.asIdeal ≤ m₁ → q.asIdeal ≤ m₂ → ∀ f ∈ m₁, f ∈ m₂ by
      exact ⟨this c₁.asIdeal c₂.asIdeal hle₁ hle₂ f, this c₂.asIdeal c₁.asIdeal hle₂ hle₁ f⟩
    intro m₁ m₂ _ _ h1 h2 f hf
    obtain ⟨e, he_idem, he_span, hker⟩ := hπ.exists_idempotent_mul_mem_jacobson f
    have he₁ : e ∈ m₁ := (mem_maximal_iff_idempotent he_span hker).mp hf
    have h1e_not₁ : 1 - e ∉ m₁ := fun h ↦
      m₁.ne_top_iff_one.mp ‹m₁.IsMaximal›.ne_top (by simpa using m₁.add_mem h he₁)
    have h1e_notq : 1 - e ∉ q.asIdeal := fun h ↦ h1e_not₁ (h1 h)
    have he_q : e ∈ q.asIdeal := by
      have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_idem.eq, sub_self]
      have h0q : (1 - e) * e ∈ q.asIdeal := by rw [h0]; exact q.asIdeal.zero_mem
      exact (q.isPrime.mem_or_mem h0q).resolve_left h1e_notq
    exact (mem_maximal_iff_idempotent he_span hker).mpr (h2 he_q)
  · rw [← hπ.zeroLocus_jacobson_eq_closedPoints]
    exact isClosed_zeroLocus _

/-- `π : H →+* ∏ K_i` restricts to a bijection between idempotents of `H` and subsets of `I`. -/
theorem existsUnique_idempotent_of_subset (hπ : π.IsZariskian) (S : Set I) :
    ∃! e : H, IsIdempotentElem e ∧ ∀ i, (i ∈ S → π e i = 1) ∧ (i ∉ S → π e i = 0) := by
  classical
  let eS : ∀ i, K i := fun i ↦ if i ∈ S then 1 else 0
  have heS : IsIdempotentElem eS := by
    change eS * eS = eS
    ext i
    simp only [Pi.mul_apply, eS]
    split_ifs <;> simp
  obtain ⟨e, ⟨he_idem, he_eq⟩, he_uniq⟩ := hπ.existsUnique_idempotent_lift heS
  have hiff (x : H) : π x = eS ↔ ∀ i, (i ∈ S → π x i = 1) ∧ (i ∉ S → π x i = 0) := by
    constructor
    · intro h i
      rw [h]
      exact ⟨fun hi ↦ ite_eq_left hi, fun hi ↦ ite_eq_right hi⟩
    · intro h
      ext i
      by_cases hi : i ∈ S
      · simp [eS, hi, (h i).1 hi]
      · simp [eS, hi, (h i).2 hi]
  exact ⟨e, ⟨he_idem, (hiff e).mp he_eq⟩, fun e' ⟨h1, h2⟩ ↦ he_uniq e' ⟨h1, (hiff e').mpr h2⟩⟩

/-- If `π : H →+* ∏ K_i` is Zariskian into a product of fields, then `π₀(Spec H)` is
**extremally disconnected**. -/
theorem extremallyDisconnected_connectedComponents (hπ : π.IsZariskian) :
    ExtremallyDisconnected (_root_.ConnectedComponents (PrimeSpectrum H)) := by
  classical
  have : IsWLocalRing H := hπ.isWLocalRing
  suffices hED : ExtremallyDisconnected (closedPoints (PrimeSpectrum H)) by
    exact extremallyDisconnected_of_homeo
      (WLocalSpace.closedPointsHomeomorph (X := PrimeSpectrum H))
  refine ⟨fun U hU ↦ ?_⟩
  let clopen (e : H) : Set (closedPoints (PrimeSpectrum H)) :=
    { x | e ∉ x.val.asIdeal }
  let S : Set I :=
    { i | ∃ e : H, IsIdempotentElem e ∧ clopen e ⊆ U ∧ π e i = 1 }
  obtain ⟨eU, ⟨heU_idem, heU_π⟩, -⟩ := hπ.existsUnique_idempotent_of_subset S
  have hclopen_open : ∀ e : H, IsOpen (clopen e) := fun e ↦
    (PrimeSpectrum.isOpen_basicOpen (a := e)).preimage continuous_subtypeVal
  have hclopen_closed : ∀ e : H, IsIdempotentElem e → IsClosed (clopen e) := by
    intro e he
    have heq : clopen e = (Subtype.val ⁻¹' (zeroLocus ({1 - e} : Set H))) := by
      ext ⟨p, _⟩
      simp only [clopen, Set.mem_ofPred_eq, Set.mem_preimage, mem_zeroLocus,
        Set.singleton_subset_iff, SetLike.mem_coe]
      constructor
      · intro hnot
        have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
        have h0p : (1 - e) * e ∈ p.asIdeal := by rw [h0]; exact p.asIdeal.zero_mem
        exact (p.isPrime.mem_or_mem h0p).resolve_right hnot
      · intro h1e he_mem
        exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
          (by simpa using p.asIdeal.add_mem h1e he_mem) isUnit_one)
    rw [heq]
    exact (isClosed_zeroLocus _).preimage continuous_subtypeVal
  have hsub : U ⊆ clopen eU := by
    intro x hx
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVopen, rfl⟩ := hU
    obtain ⟨_, ⟨f, rfl⟩, hfx, hfV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hVopen x.val hx
    obtain ⟨e, he_idem, he_span, hker⟩ := hπ.exists_idempotent_mul_mem_jacobson f
    have hcl_eq : clopen e = { y : closedPoints (PrimeSpectrum H) | f ∉ y.val.asIdeal } := by
      ext y
      have : y.val.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal y.val).mp
          (mem_closedPoints_iff.mp y.property)
      simp only [clopen, Set.mem_ofPred_eq, mem_maximal_iff_idempotent he_span hker]
    have hcl_sub : clopen e ⊆ Subtype.val ⁻¹' V := by
      intro y hy
      rw [hcl_eq] at hy
      exact hfV hy
    have hprod_eq : e * eU = e := by
      have h1 : IsIdempotentElem (e * eU) := he_idem.mul heU_idem
      have he_val (i : I) : π e i = 0 ∨ π e i = 1 :=
        eq_zero_or_one_of_mul_self (by simpa [map_mul] using congrFun (congrArg π he_idem.eq) i)
      have hπprod : ∀ i, (π e i = 1 → π (e * eU) i = 1) ∧ (π e i ≠ 1 → π (e * eU) i = 0) := by
        intro i
        constructor
        · intro h1'
          have hiS : i ∈ S := ⟨e, he_idem, hcl_sub, h1'⟩
          rw [map_mul, Pi.mul_apply, h1', (heU_π i).1 hiS, mul_one]
        · intro hne
          have h0 : π e i = 0 := (he_val i).resolve_right hne
          rw [map_mul, Pi.mul_apply, h0, zero_mul]
      have h2 : ∀ i, (π e i = 1 → π e i = 1) ∧ (π e i ≠ 1 → π e i = 0) := fun i ↦
        ⟨_root_.id, fun hne ↦ (he_val i).resolve_right hne⟩
      obtain ⟨_, _, huniqS⟩ := hπ.existsUnique_idempotent_of_subset { i | π e i = 1 }
      exact (huniqS (e * eU) ⟨h1, hπprod⟩).trans (huniqS e ⟨he_idem, h2⟩).symm
    have hex : e ∉ x.val.asIdeal := by
      have : x.val.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal x.val).mp
          (mem_closedPoints_iff.mp x.property)
      exact mt (mem_maximal_iff_idempotent he_span hker).mpr hfx
    intro heUx
    exact hex (hprod_eq ▸ Ideal.mul_mem_left _ e heUx)
  have hcl_eq_clopen : closure U = clopen eU := by
    refine le_antisymm (closure_minimal hsub (hclopen_closed eU heU_idem)) ?_
    intro x hx
    rw [mem_closure_iff]
    intro W hW hxW
    rw [isOpen_induced_iff] at hW
    obtain ⟨V, hVopen, rfl⟩ := hW
    obtain ⟨_, ⟨g, rfl⟩, hgx, hgV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hVopen x.val hxW
    obtain ⟨e', he'_idem, he'_span, hker'⟩ := hπ.exists_idempotent_mul_mem_jacobson g
    have : x.val.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x.val).mp (mem_closedPoints_iff.mp x.property)
    have he'x : e' ∉ x.val.asIdeal :=
      mt (mem_maximal_iff_idempotent he'_span hker').mpr hgx
    have hprod_not : eU * e' ∉ x.val.asIdeal :=
      fun h ↦ (x.val.isPrime.mem_or_mem h).elim hx he'x
    have hprod_ne : π (eU * e') ≠ 0 := by
      intro h0
      have hjac : eU * e' ∈ Ideal.jacobson (⊥ : Ideal H) := hπ.jacobson_eq_ker.symm ▸ h0
      exact hprod_not (mem_maximal_of_mem_jacobson_bot hjac)
    obtain ⟨i, hi⟩ : ∃ i, π (eU * e') i ≠ 0 := Function.ne_iff.mp hprod_ne
    rw [map_mul, Pi.mul_apply] at hi
    have hi_eU : π eU i ≠ 0 := left_ne_zero_of_mul hi
    have hi_e' : π e' i ≠ 0 := right_ne_zero_of_mul hi
    have hiS : i ∈ S := by
      by_contra hnot
      exact hi_eU ((heU_π i).2 hnot)
    obtain ⟨e, -, he_sub, he_i⟩ := hiS
    have hee'_i : π (e * e') i ≠ 0 := by
      rw [map_mul, Pi.mul_apply, he_i, one_mul]; exact hi_e'
    have hee'_not_jac : e * e' ∉ Ideal.jacobson (⊥ : Ideal H) := by
      rw [hπ.jacobson_eq_ker, RingHom.mem_ker]
      intro h0; exact hee'_i (congrFun h0 i)
    rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hee'_not_jac
    push Not at hee'_not_jac
    obtain ⟨m, hm_max, hm_not⟩ := hee'_not_jac
    have : m.IsMaximal := hm_max
    let y : closedPoints (PrimeSpectrum H) :=
      ⟨⟨m, hm_max.isPrime⟩, mem_closedPoints_iff.mpr
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm_max)⟩
    have hy_e : e ∉ m := fun h ↦ hm_not (Ideal.mul_mem_right e' m h)
    have hy_e' : e' ∉ m := fun h ↦ hm_not (Ideal.mul_mem_left m e h)
    have hy_g : g ∉ m := mt (mem_maximal_iff_idempotent he'_span hker').mp hy_e'
    exact ⟨y, hgV hy_g, he_sub hy_e⟩
  rw [hcl_eq_clopen]
  exact hclopen_open eU

end RingHom.IsZariskian

namespace HenselizationAlong

variable (P : MorphismProperty CommRingCat.{u}) [P.IsMultiplicative]
variable [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
variable [MorphismProperty.PreIndSpreads.{u} P]
variable (R : Type u) [CommRing R] [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of R))]
variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [Algebra R (∀ i, K i)]

/-- For `H = H_P(R → ∏ K_i)` with `isLocalIso ≤ P`, the Jacobson radical of `H` equals `ker π`. -/
theorem jacobson_eq_ker_toBase (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    Ideal.jacobson (⊥ : Ideal (HenselizationAlong P R (∀ i, K i))) =
      RingHom.ker (toBase P R (∀ i, K i)).toRingHom :=
  RingHom.IsZariskian.jacobson_eq_ker ((isHenselianAlong_toBase P R (∀ i, K i)).mono hZar)

/-- `H = H_P(R → ∏ K_i)` is a **w-local ring** for any `P ≥ isLocalIso`. -/
theorem isWLocalRing (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    IsWLocalRing (HenselizationAlong P R (∀ i, K i)) :=
  RingHom.IsZariskian.isWLocalRing ((isHenselianAlong_toBase P R (∀ i, K i)).mono hZar)

/-- `π₀(Spec H)` is **extremally disconnected** for `H = H_P(R → ∏ K_i)` (`isLocalIso ≤ P`). -/
theorem extremallyDisconnected_connectedComponents (hZar : CommRingCat.isLocalIso.{u} ≤ P) :
    ExtremallyDisconnected
      (_root_.ConnectedComponents (PrimeSpectrum (HenselizationAlong P R (∀ i, K i)))) :=
  RingHom.IsZariskian.extremallyDisconnected_connectedComponents
    ((isHenselianAlong_toBase P R (∀ i, K i)).mono hZar)

omit [MorphismProperty.PreIndSpreads.{u} P] in
/-- If `P ≤ CommRingCat.etale` and every prime ideal of `R` is the kernel of some coordinate
`R → K i`, then `H_P(R → ∏ K_i)` is faithfully flat over `R`. -/
theorem faithfullyFlat_of_exists_comap (hEt : P ≤ CommRingCat.etale.{u})
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i : I,
      RingHom.ker ((Pi.evalRingHom K i).comp (algebraMap R (∀ i, K i))) = p.asIdeal) :
    Module.FaithfullyFlat R (HenselizationAlong P R (∀ i, K i)) := by
  let H := HenselizationAlong P R (∀ i, K i)
  let π := toBase P R (∀ i, K i)
  have : Algebra.IndEtale R H := by
    rw [← RingHom.IndEtale.algebraMap_iff, RingHom.IndEtale.iff_ind_etale]
    exact MorphismProperty.ind_mono hEt _ (ind_mem P R (∀ i, K i))
  have : Module.Flat R H := inferInstance
  rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨RingHom.flat_algebraMap_iff.mpr inferInstance, fun p ↦ ?_⟩
  obtain ⟨i, hi⟩ := hsurj p
  let φ : H →+* K i := (Pi.evalRingHom K i).comp π.toRingHom
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  refine ⟨⟨RingHom.ker φ, inferInstance⟩, ?_⟩
  ext r
  change r ∈ (RingHom.ker φ).comap (algebraMap R H) ↔ r ∈ p.asIdeal
  rw [← hi, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  simp only [φ, RingHom.comp_apply, Pi.evalRingHom_apply, AlgHom.toRingHom_eq_ofClass,
    RingHom.coe_ofClass, AlgHom.commutes]

end HenselizationAlong

end ProductOfFields

/-! ## Section 4: Ind-Zariski cover (`ZariskizationCover`) -/

namespace HenselizationAlong

section IndZariskiCover

variable (R : Type u) [CommRing R]

/-- The generalized Zariskization of `R` along `R → ∏_{p ∈ Spec R} κ(p)`:
the filtered colimit of all local-isomorphism `R`-algebras mapping to the product of all
residue fields of `R`. -/
def ZariskizationCover : Type u :=
  HenselizationAlong CommRingCat.isLocalIso.{u} R (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField)

instance : CommRing (ZariskizationCover R) :=
  inferInstanceAs (CommRing (HenselizationAlong CommRingCat.isLocalIso.{u} R _))

instance : Algebra R (ZariskizationCover R) :=
  inferInstanceAs (Algebra R (HenselizationAlong CommRingCat.isLocalIso.{u} R _))

instance : Algebra.IndZariski R (ZariskizationCover R) :=
  indZariski R (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField)

instance : Module.FaithfullyFlat R (ZariskizationCover R) := by
  refine faithfullyFlat_of_exists_comap CommRingCat.isLocalIso.{u} R
    (fun p : PrimeSpectrum R ↦ p.asIdeal.ResidueField) CommRingCat.isLocalIso_le_etale fun p ↦ ?_
  refine ⟨p, ?_⟩
  ext r
  simp only [RingHom.mem_ker, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.algebraMap_apply]
  exact Ideal.algebraMap_residueField_eq_zero

instance : IsWLocalRing (ZariskizationCover R) :=
  isWLocalRing CommRingCat.isLocalIso.{u} R
    (fun p : PrimeSpectrum R ↦ p.asIdeal.ResidueField) le_rfl

instance :
    ExtremallyDisconnected (_root_.ConnectedComponents (PrimeSpectrum (ZariskizationCover R))) :=
  extremallyDisconnected_connectedComponents CommRingCat.isLocalIso.{u} R
    (fun p : PrimeSpectrum R ↦ p.asIdeal.ResidueField) le_rfl

end IndZariskiCover

end HenselizationAlong


end
