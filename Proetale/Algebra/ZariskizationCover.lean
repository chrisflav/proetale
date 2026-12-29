/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.Topology.ExtremallyDisconnected
import Proetale.Algebra.HenselizationAlong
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

/-- For any finite family of elements in a maximal ideal `m` of a ring `H` Zariskian over a
product of fields, there is an idempotent `e ∉ m` such that `e * a k ∈ J(H)` for every `k`. -/
lemma exists_idempotent_notMem_maximal_finset (hπ : π.IsZariskian)
    {m : Ideal H} [m.IsMaximal] {ι : Type*} (s : Finset ι) (a : ι → H)
    (ha : ∀ k ∈ s, a k ∈ m) :
    ∃ e : H, IsIdempotentElem e ∧ e ∉ m ∧
      ∀ k ∈ s, e * a k ∈ Ideal.jacobson (⊥ : Ideal H) := by
  classical
  let eOf (k : ι) : H := (hπ.exists_idempotent_mul_mem_jacobson (a k)).choose
  have heOf_spec (k : ι) := (hπ.exists_idempotent_mul_mem_jacobson (a k)).choose_spec
  let e : H := ∏ k ∈ s, (1 - eOf k)
  have he_idem : IsIdempotentElem e := by
    have : ∀ (t : Finset ι), IsIdempotentElem (∏ k ∈ t, (1 - eOf k)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp [IsIdempotentElem]
      | cons k t hk ih =>
        rw [Finset.prod_cons]
        exact (heOf_spec k).1.one_sub.mul ih
    exact this s
  have he_not : e ∉ m := by
    intro hmem
    obtain ⟨k, hk_s, hk_mem⟩ := ‹m.IsMaximal›.isPrime.prod_mem_iff.mp hmem
    have hek : eOf k ∈ m :=
      (mem_maximal_iff_idempotent (heOf_spec k).2.1 (heOf_spec k).2.2).mp (ha k hk_s)
    exact ‹m.IsMaximal›.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem hk_mem hek) isUnit_one)
  refine ⟨e, he_idem, he_not, fun k hk ↦ ?_⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun j ↦ 1 - eOf j) hk
  dsimp only [e]
  rw [hd, mul_right_comm]
  exact Ideal.mul_mem_right d _ (heOf_spec k).2.2

/-- **General rigidity of Zariskian homomorphisms into a common product of fields**: if
`f₁ : H₁ →+* ∏ K_i` and `f₂ : H₂ →+* ∏ K_i` are Zariskian and `Φ : H₁ →+* H₂` satisfies
`f₂ ∘ Φ = f₁`, then `Φ` is **bijective** as soon as the induced local ring map
`Localization.AtPrime (n.comap Φ) →+* Localization.AtPrime n` is bijective at every maximal
ideal `n` of `H₂`.

Unifies weakly étale rigidity (`WeaklyEtaleIndEtale.lean`, supplying Olivier's theorem as the
local oracle) and Stacks 097G (`IndBijectiveOnStalks.lean`, supplying `BijectiveOnStalks`). -/
theorem bijective_of_bijective_localRingHom {H₁ H₂ : Type u} [CommRing H₁] [CommRing H₂]
    {I : Type u} {K : I → Type u} [∀ i, Field (K i)]
    {f₁ : H₁ →+* ∀ i, K i} {f₂ : H₂ →+* ∀ i, K i}
    (hf₁ : f₁.IsZariskian) (hf₂ : f₂.IsZariskian)
    {Φ : H₁ →+* H₂} (hcomm : f₂.comp Φ = f₁)
    (hloc : ∀ (n : Ideal H₂) [n.IsMaximal],
      haveI : (n.comap Φ).IsPrime := ‹n.IsMaximal›.isPrime.comap Φ
      Function.Bijective (Localization.localRingHom (n.comap Φ) n Φ rfl)) :
    Function.Bijective Φ := by
  classical
  let : Algebra H₁ H₂ := Φ.toAlgebra
  have hJ_preimage : (Ideal.jacobson (⊥ : Ideal H₂)).comap Φ = Ideal.jacobson (⊥ : Ideal H₁) := by
    rw [hf₁.jacobson_eq_ker, hf₂.jacobson_eq_ker]
    ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    rw [← RingHom.comp_apply, hcomm]
  have hidem_bij : ∀ e : H₂, IsIdempotentElem e →
      ∃! e₀ : H₁, IsIdempotentElem e₀ ∧ Φ e₀ = e := by
    intro e he
    let U : Set I := { q | f₂ e q = 1 }
    obtain ⟨e₀, ⟨he₀_idem, he₀_π⟩, he₀_uniq⟩ := hf₁.existsUnique_idempotent_of_subset U
    obtain ⟨_, _, he_uniq⟩ := hf₂.existsUnique_idempotent_of_subset U
    have he_π : ∀ q, (q ∈ U → f₂ e q = 1) ∧ (q ∉ U → f₂ e q = 0) := by
      intro q
      have hval : f₂ e q = 0 ∨ f₂ e q = 1 :=
        eq_zero_or_one_of_mul_self
          (by simpa [map_mul] using congrFun (congrArg f₂ he.eq) q)
      exact ⟨_root_.id, fun hne ↦ hval.resolve_right hne⟩
    refine ⟨e₀, ⟨he₀_idem, ?_⟩, ?_⟩
    · refine (he_uniq (Φ e₀) ⟨he₀_idem.map Φ, fun q ↦ ?_⟩).trans (he_uniq e ⟨he, he_π⟩).symm
      rw [← RingHom.comp_apply, hcomm]; exact he₀_π q
    · intro e₁ ⟨he₁_idem, he₁_eq⟩
      refine he₀_uniq e₁ ⟨he₁_idem, fun q ↦ ?_⟩
      rw [← hcomm, RingHom.comp_apply, he₁_eq]
      exact he_π q
  have hex_max : ∀ (m : Ideal H₁) [m.IsMaximal],
      ∃ (n : Ideal H₂), n.IsMaximal ∧ n.comap Φ = m := by
    intro m hm
    have hne : m.map Φ ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.map] at htop
      obtain ⟨l, hl, hsum⟩ :=
        (Finsupp.mem_span_image_iff_linearCombination H₂ (v := Φ)).mp htop
      have hs_sub : ∀ a ∈ l.support, a ∈ m := fun a ha ↦ (Finsupp.mem_supported H₂ _).mp hl ha
      obtain ⟨eProd, -, heProd_not, heProd_jac_mul⟩ :=
        hf₁.exists_idempotent_notMem_maximal_finset l.support _root_.id hs_sub
      have hΦ_jac : Φ eProd ∈ Ideal.jacobson (⊥ : Ideal H₂) := by
        have hsum' : ∑ a ∈ l.support, l a * Φ a = 1 := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hsum
        have hmul : Φ eProd = ∑ a ∈ l.support, l a * Φ (eProd * a) := by
          calc Φ eProd = Φ eProd * 1 := (mul_one _).symm
            _ = Φ eProd * ∑ a ∈ l.support, l a * Φ a := by rw [hsum']
            _ = ∑ a ∈ l.support, Φ eProd * (l a * Φ a) := by rw [Finset.mul_sum]
            _ = ∑ a ∈ l.support, l a * Φ (eProd * a) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [map_mul]; ring
        rw [hmul]
        refine Ideal.sum_mem _ fun a ha ↦ Ideal.mul_mem_left _ (l a) ?_
        have hJ_R : eProd * a ∈ Ideal.jacobson (⊥ : Ideal H₁) := heProd_jac_mul a ha
        rwa [← hJ_preimage, Ideal.mem_comap] at hJ_R
      have heProd_jac : eProd ∈ Ideal.jacobson (⊥ : Ideal H₁) := by
        rwa [← hJ_preimage, Ideal.mem_comap]
      exact heProd_not (mem_maximal_of_mem_jacobson_bot heProd_jac)
    obtain ⟨n, hn_max, hn_le⟩ := Ideal.exists_le_maximal (m.map Φ) hne
    refine ⟨n, hn_max, ?_⟩
    have hle : m ≤ n.comap Φ := Ideal.map_le_iff_le_comap.mp hn_le
    exact (hm.eq_of_le (hn_max.isPrime.comap Φ).ne_top hle).symm
  have (m : Ideal H₁) [m.IsMaximal] : (hex_max m).choose.IsPrime :=
    (hex_max m).choose_spec.1.isPrime
  let g_loc (m : Ideal H₁) [m.IsMaximal] :
      H₂ →ₗ[H₁] Localization.AtPrime (hex_max m).choose :=
    (IsScalarTower.toAlgHom H₁ H₂ (Localization.AtPrime (hex_max m).choose)).toLinearMap
  have hloc_n : ∀ (m : Ideal H₁) [m.IsMaximal], IsLocalizedModule m.primeCompl (g_loc m) := by
    intro m hm
    let n : Ideal H₂ := (hex_max m).choose
    have hn_max : n.IsMaximal := (hex_max m).choose_spec.1
    have hn_comap : n.comap Φ = m := (hex_max m).choose_spec.2
    refine IsLocalizedModule.mk ?_ ?_ ?_
    · rintro ⟨s, hs⟩
      have hΦs : Φ s ∈ n.primeCompl := by
        change Φ s ∉ n
        rwa [← Ideal.mem_comap, hn_comap]
      have hunit : IsUnit (algebraMap H₁ (Localization.AtPrime n) s) := by
        rw [IsScalarTower.algebraMap_apply H₁ H₂ (Localization.AtPrime n)]
        exact IsLocalization.map_units _ ⟨Φ s, hΦs⟩
      convert hunit.map (Algebra.lmul H₁ (Localization.AtPrime n)).toRingHom
      ext x
      dsimp only [n]
      rw [Module.algebraMap_end_apply, Algebra.smul_def]
      rfl
    · intro z
      obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective n.primeCompl z
      obtain ⟨e, he_idem, he_span, hker⟩ := hf₂.exists_idempotent_mul_mem_jacobson t
      have he_not : e ∉ n :=
        mt (mem_maximal_iff_idempotent he_span hker).mpr ht
      obtain ⟨s, ⟨-, hΦs⟩, -⟩ := hidem_bij e he_idem
      have hs_not : s ∉ m := by
        rw [← hn_comap, Ideal.mem_comap, hΦs]; exact he_not
      rw [Ideal.mem_span_singleton] at he_span
      obtain ⟨c, hct⟩ := he_span
      refine ⟨⟨b * c, ⟨s, hs_not⟩⟩, ?_⟩
      change s • IsLocalization.mk' (Localization.AtPrime n) b ⟨t, ht⟩ =
        algebraMap H₂ (Localization.AtPrime n) (b * c)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply H₁ H₂ (Localization.AtPrime n),
        show algebraMap H₁ H₂ s = Φ s from rfl, hΦs, hct, map_mul,
        mul_comm (algebraMap H₂ (Localization.AtPrime n) t), mul_assoc,
        show algebraMap H₂ (Localization.AtPrime n) t =
          algebraMap H₂ (Localization.AtPrime n) (⟨t, ht⟩ : n.primeCompl) from rfl,
        IsLocalization.mk'_spec', ← map_mul, mul_comm]
    · intro x y hxy
      change algebraMap H₂ (Localization.AtPrime n) x =
        algebraMap H₂ (Localization.AtPrime n) y at hxy
      rw [IsLocalization.eq_iff_exists n.primeCompl] at hxy
      obtain ⟨⟨t, ht⟩, htxy⟩ := hxy
      obtain ⟨e, he_idem, he_span, hker⟩ := hf₂.exists_idempotent_mul_mem_jacobson t
      have he_not : e ∉ n :=
        mt (mem_maximal_iff_idempotent he_span hker).mpr ht
      obtain ⟨s, ⟨-, hΦs⟩, -⟩ := hidem_bij e he_idem
      have hs_not : s ∉ m := by
        rw [← hn_comap, Ideal.mem_comap, hΦs]; exact he_not
      rw [Ideal.mem_span_singleton] at he_span
      obtain ⟨c, hct⟩ := he_span
      refine ⟨⟨s, hs_not⟩, ?_⟩
      change Φ s * x = Φ s * y
      rw [hΦs, hct, mul_comm t c, mul_assoc, mul_assoc, htxy]
  have hbij_loc : ∀ (m : Ideal H₁) [m.IsMaximal],
      Function.Bijective
        (IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap H₁ (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap H₁ H₂)) := by
    intro m hm
    let n : Ideal H₂ := (hex_max m).choose
    have hn_max : n.IsMaximal := (hex_max m).choose_spec.1
    have hn_comap : n.comap Φ = m := (hex_max m).choose_spec.2
    have hbij_local_aux :
        ∀ (m' : Ideal H₁) [m'.IsMaximal] (hm' : n.comap Φ = m'),
          Function.Bijective (Localization.localRingHom m' n Φ hm'.symm) := by
      rintro m' hm' rfl
      exact hloc n
    have hbij_local : Function.Bijective (Localization.localRingHom m n Φ hn_comap.symm) :=
      hbij_local_aux m hn_comap
    have hmap_eq :
        (IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap H₁ (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap H₁ H₂) : Localization.AtPrime m → Localization.AtPrime n) =
        Localization.localRingHom m n Φ hn_comap.symm := by
      let f1 : Localization.AtPrime m →ₗ[H₁] Localization.AtPrime n :=
        IsLocalizedModule.map m.primeCompl
          (Algebra.linearMap H₁ (Localization.AtPrime m))
          (g_loc m)
          (Algebra.linearMap H₁ H₂)
      let f2 : Localization.AtPrime m →ₗ[H₁] Localization.AtPrime n :=
        { toFun := Localization.localRingHom m n Φ hn_comap.symm
          map_add' := map_add _
          map_smul' := fun r x ↦ by
            simp only [Algebra.smul_def, RingHom.id_apply, map_mul]
            congr 1
            exact Localization.localRingHom_to_map m n Φ hn_comap.symm r }
      suffices hlin : f1 = f2 from congrArg DFunLike.coe hlin
      refine IsLocalizedModule.ext m.primeCompl
        (Algebra.linearMap H₁ (Localization.AtPrime m))
        (IsLocalizedModule.map_units (g_loc m)) ?_
      refine LinearMap.ext fun r ↦ ?_
      change f1 (algebraMap H₁ (Localization.AtPrime m) r) =
        Localization.localRingHom m n Φ hn_comap.symm (algebraMap H₁ (Localization.AtPrime m) r)
      rw [Localization.localRingHom_to_map]
      exact IsLocalizedModule.map_apply m.primeCompl
        (Algebra.linearMap H₁ (Localization.AtPrime m))
        (g_loc m)
        (Algebra.linearMap H₁ H₂) r
    rw [hmap_eq]
    exact hbij_local
  exact @bijective_of_isLocalized_maximal H₁ H₁ H₂ _ _ _ _ _
    (fun m _ ↦ Localization.AtPrime m) _ _
    (fun m _ ↦ Algebra.linearMap H₁ (Localization.AtPrime m)) _
    (fun m _ ↦ Localization.AtPrime (hex_max m).choose) _ _
    g_loc (fun m _ ↦ hloc_n m)
    (Algebra.linearMap H₁ H₂)
    hbij_loc

end RingHom.IsZariskian

section RetractionOfInd

/-- **General retraction criterion for `P`-Henselian homomorphisms into products of fields**:
if `π : H →+* ∏ K_i` is `P`-Henselian and `D` is a faithfully flat `Ind-P` `H`-algebra such that
for every coordinate `i` and prime `q` of `D` lying over `p = ker(π_i)` the residue field `κ(q)`
embeds over `κ(p)` into `K_i`, then `D` admits a retraction `D →+* H`.

Specializes both to `P = isLocalIso` (`ZariskizationCover`, arbitrary fields `K_i`) and to
`P = etale` (`WContractibleCover`, algebraically closed fields `K_i`). -/
theorem RingHom.IsHenselianAlong.exists_retraction_of_ind_faithfullyFlat
    {P : MorphismProperty CommRingCat.{u}} [P.ContainsIdentities]
    [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {H : Type u} [CommRing H] {I : Type u} {K : I → Type u} [∀ i, Field (K i)]
    {π : H →+* ∀ i, K i} (hπ : π.IsHenselianAlong P)
    (D : Type u) [CommRing D] [Algebra H D]
    (hD : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap H D)))
    [Module.FaithfullyFlat H D]
    (hlift : ∀ (i : I) (p : PrimeSpectrum H) (q : PrimeSpectrum D)
      (_ : q.asIdeal.LiesOver p.asIdeal)
      (ιp : p.asIdeal.ResidueField →+* K i),
      letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
      letI : Algebra p.asIdeal.ResidueField (K i) := ιp.toAlgebra
      Nonempty (q.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField] K i)) :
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
    let ιp : p.asIdeal.ResidueField →+* K i :=
      Ideal.ResidueField.lift p.asIdeal πi (fun _ h ↦ h) (fun _ h ↦ isUnit_iff_ne_zero.mpr h)
    let : Algebra p.asIdeal.ResidueField (K i) := ιp.toAlgebra
    obtain ⟨ιq⟩ := hlift i p q hlo ιp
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
  obtain ⟨f, ⟨hf1, -⟩, -⟩ := hπ.existsUnique_retraction_of_ind (algebraMap H D) hD v hv
  exact ⟨f, hf1⟩

/-- If `π : H →+* ∏ K_i` is Zariskian into ANY product of fields, then every faithfully flat
ind-Zariski `H`-algebra `D` admits a retraction `D →+* H`. -/
theorem RingHom.IsZariskian.exists_retraction_of_indZariski_faithfullyFlat
    {H : Type u} [CommRing H] {I : Type u} {K : I → Type u} [∀ i, Field (K i)]
    {π : H →+* ∀ i, K i} (hπ : π.IsZariskian)
    (D : Type u) [CommRing D] [Algebra H D]
    [Algebra.IndZariski H D] [Module.FaithfullyFlat H D] :
    ∃ f : D →+* H, f.comp (algebraMap H D) = RingHom.id H := by
  have hD : MorphismProperty.ind.{u} CommRingCat.isLocalIso.{u}
      (CommRingCat.ofHom (algebraMap H D)) := by
    rwa [← RingHom.IndZariski.iff_ind_isLocalIso, RingHom.IndZariski.algebraMap_iff]
  refine hπ.exists_retraction_of_ind_faithfullyFlat D hD fun i p q hlo ιp ↦ ?_
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  let : Algebra p.asIdeal.ResidueField (K i) := ιp.toAlgebra
  have hbij_loc : Function.Bijective
      (Localization.localRingHom p.asIdeal q.asIdeal (algebraMap H D) hlo.over) :=
    (Algebra.IndZariski.bijectiveOnStalks_algebraMap H D).localRingHom_of_eq hlo.over
  have hbij_res : Function.Bijective
      (algebraMap p.asIdeal.ResidueField q.asIdeal.ResidueField) := by
    refine ⟨RingHom.injective _, fun y ↦ ?_⟩
    obtain ⟨x', m', hm', rfl⟩ := IsFractionRing.div_surjective (A := D ⧸ q.asIdeal) y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m'
    have hm_not : m ∉ q.asIdeal := by
      intro hmem
      have hm0 : (Ideal.Quotient.mk q.asIdeal m : D ⧸ q.asIdeal) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      exact nonZeroDivisors.ne_zero hm' hm0
    obtain ⟨z, hz⟩ := hbij_loc.surjective (IsLocalization.mk' (Localization.AtPrime q.asIdeal)
      x (⟨m, hm_not⟩ : q.asIdeal.primeCompl))
    obtain ⟨⟨r, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    have hsm_eq : algebraMap p.asIdeal.ResidueField q.asIdeal.ResidueField
        (algebraMap H p.asIdeal.ResidueField r / algebraMap H p.asIdeal.ResidueField s) =
        algebraMap D q.asIdeal.ResidueField x / algebraMap D q.asIdeal.ResidueField m := by
      have hs0 : algebraMap H p.asIdeal.ResidueField s ≠ 0 := by
        rw [ne_eq, Ideal.algebraMap_residueField_eq_zero]; exact hs
      have hm0 : algebraMap D q.asIdeal.ResidueField m ≠ 0 := by
        rw [ne_eq, Ideal.algebraMap_residueField_eq_zero]; exact hm_not
      rw [map_div₀, ← IsScalarTower.algebraMap_apply H p.asIdeal.ResidueField _ r,
        ← IsScalarTower.algebraMap_apply H p.asIdeal.ResidueField _ s,
        IsScalarTower.algebraMap_apply H D _ r, IsScalarTower.algebraMap_apply H D _ s]
      rw [Localization.localRingHom_mk'] at hz
      obtain ⟨⟨c, hc⟩, hce⟩ := (IsLocalization.eq (S := Localization.AtPrime q.asIdeal)).mp hz
      have hce' := congrArg (algebraMap D q.asIdeal.ResidueField) hce
      simp only [map_mul] at hce'
      have hc0 : algebraMap D q.asIdeal.ResidueField c ≠ 0 := by
        rw [ne_eq, Ideal.algebraMap_residueField_eq_zero]; exact hc
      have hs0' : algebraMap D q.asIdeal.ResidueField (algebraMap H D s) ≠ 0 := by
        rw [← IsScalarTower.algebraMap_apply H D _,
          IsScalarTower.algebraMap_apply H p.asIdeal.ResidueField _]
        exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
          (mem_nonZeroDivisors_of_ne_zero hs0)
      have hmul := mul_left_cancel₀ hc0 hce'
      rw [div_eq_div_iff hs0' hm0, mul_comm, hmul, mul_comm]
    refine ⟨algebraMap H p.asIdeal.ResidueField r / algebraMap H p.asIdeal.ResidueField s, ?_⟩
    rw [hsm_eq, Ideal.algebraMap_quotient_residueField_mk,
      Ideal.algebraMap_quotient_residueField_mk]
  let e : p.asIdeal.ResidueField ≃ₐ[p.asIdeal.ResidueField] q.asIdeal.ResidueField :=
    AlgEquiv.ofBijective (Algebra.ofId p.asIdeal.ResidueField q.asIdeal.ResidueField) hbij_res
  exact ⟨(Algebra.ofId p.asIdeal.ResidueField (K i)).comp e.symm.toAlgHom⟩

end RetractionOfInd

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
/-- If `P ≤ CommRingCat.flat` and every prime ideal of `R` is the kernel of some coordinate
`R → K i`, then `H_P(R → ∏ K_i)` is faithfully flat over `R` (no `Etale` required). -/
theorem faithfullyFlat_of_exists_comap (hFlat : P ≤ CommRingCat.flat.{u})
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i : I,
      RingHom.ker ((Pi.evalRingHom K i).comp (algebraMap R (∀ i, K i))) = p.asIdeal) :
    Module.FaithfullyFlat R (HenselizationAlong P R (∀ i, K i)) := by
  let H := HenselizationAlong P R (∀ i, K i)
  let π := toBase P R (∀ i, K i)
  have : Module.Flat R H := Module.Flat.of_ind hFlat (ind_mem P R (∀ i, K i))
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
    (fun p : PrimeSpectrum R ↦ p.asIdeal.ResidueField) CommRingCat.isLocalIso_le_flat fun p ↦ ?_
  refine ⟨p, ?_⟩
  ext r
  simp only [RingHom.mem_ker, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.algebraMap_apply]
  exact Ideal.algebraMap_residueField_eq_zero

/-- Every faithfully flat, ind-Zariski algebra over `ZariskizationCover R` has a retraction. -/
theorem ZariskizationCover.exists_retraction
    (D : Type u) [CommRing D] [Algebra (ZariskizationCover R) D]
    [Algebra.IndZariski (ZariskizationCover R) D]
    [Module.FaithfullyFlat (ZariskizationCover R) D] :
    ∃ f : D →+* ZariskizationCover R,
      f.comp (algebraMap (ZariskizationCover R) D) = RingHom.id _ := by
  let : Algebra (HenselizationAlong CommRingCat.isLocalIso.{u} R
      (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField)) D :=
    ‹Algebra (ZariskizationCover R) D›
  have : Algebra.IndZariski (HenselizationAlong CommRingCat.isLocalIso.{u} R
      (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField)) D :=
    ‹Algebra.IndZariski (ZariskizationCover R) D›
  have : Module.FaithfullyFlat (HenselizationAlong CommRingCat.isLocalIso.{u} R
      (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField)) D :=
    ‹Module.FaithfullyFlat (ZariskizationCover R) D›
  exact (isZariskian_toBase R (∀ p : PrimeSpectrum R, p.asIdeal.ResidueField))
    |>.exists_retraction_of_indZariski_faithfullyFlat D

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
