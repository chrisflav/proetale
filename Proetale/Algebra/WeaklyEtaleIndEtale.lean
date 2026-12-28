/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.RingTheory.LocalProperties.Exactness
import Proetale.Algebra.HenselianLocalRing
import Proetale.Algebra.IndWeaklyEtale
import Proetale.Algebra.WContractibleCover

/-!
# Weakly étale algebras are ind-étale locally ind-étale (Stacks 097Z)

In this file we prove Stacks 097Z (blueprint `thm:weakly-etale-ind-etale`):
if `R → S` is weakly étale, there exists a faithfully flat ind-étale `S → T`
such that `R → T` is ind-étale.

The proof uses weakly étale rigidity for Henselian homomorphisms into products of algebraically
closed fields (`RingHom.IsHenselian.bijective_of_weaklyEtale`) together with the functoriality of
`HenselizationAlong` (`HenselizationAlong.bijective_map_of_weaklyEtale`).
-/

universe u

open CategoryTheory Limits PrimeSpectrum

noncomputable section

/-! ## Section 6: Weakly étale rigidity & direct proof of Stacks 097Z -/

namespace RingHom.IsHenselian

/-- **Weakly étale rigidity of Henselian homomorphisms into products of algebraically closed
fields**: if `f₁ : H₁ →+* ∏ K_i` and `f₂ : H₂ →+* ∏ K_i` are Henselian (with each `K_i`
algebraically closed) and `Φ : H₁ →+* H₂` is weakly étale with `f₂ ∘ Φ = f₁`, then `Φ` is
**bijective**. -/
theorem bijective_of_weaklyEtale {H₁ H₂ : Type u} [CommRing H₁] [CommRing H₂]
    {I : Type u} {K : I → Type u} [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
    {f₁ : H₁ →+* ∀ i, K i} {f₂ : H₂ →+* ∀ i, K i}
    (hf₁ : f₁.IsHenselian) (hf₂ : f₂.IsHenselian)
    {Φ : H₁ →+* H₂} (hΦ : Φ.WeaklyEtale) (hcomm : f₂.comp Φ = f₁) :
    Function.Bijective Φ := by
  classical
  let : Algebra H₁ H₂ := Φ.toAlgebra
  have : Algebra.WeaklyEtale H₁ H₂ := RingHom.weaklyEtale_algebraMap_iff.mp hΦ
  have hJ_preimage : (Ideal.jacobson (⊥ : Ideal H₂)).comap Φ = Ideal.jacobson (⊥ : Ideal H₁) := by
    rw [hf₁.isZariskian.jacobson_eq_ker, hf₂.isZariskian.jacobson_eq_ker]
    ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    rw [← RingHom.comp_apply, hcomm]
  have hidem_bij : ∀ e : H₂, IsIdempotentElem e →
      ∃! e₀ : H₁, IsIdempotentElem e₀ ∧ Φ e₀ = e := by
    intro e he
    let U : Set I := { q | f₂ e q = 1 }
    obtain ⟨e₀, ⟨he₀_idem, he₀_π⟩, he₀_uniq⟩ :=
      hf₁.isZariskian.existsUnique_idempotent_of_subset U
    obtain ⟨_, _, he_uniq⟩ :=
      hf₂.isZariskian.existsUnique_idempotent_of_subset U
    have he_π : ∀ q, (q ∈ U → f₂ e q = 1) ∧ (q ∉ U → f₂ e q = 0) := by
      intro q
      have hval : f₂ e q = 0 ∨ f₂ e q = 1 :=
        RingHom.IsZariskian.eq_zero_or_one_of_mul_self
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
      let eOf (a : H₁) : H₁ := (hf₁.isZariskian.exists_idempotent_mul_mem_jacobson a).choose
      have heOf_spec (a : H₁) := (hf₁.isZariskian.exists_idempotent_mul_mem_jacobson a).choose_spec
      let eProd : H₁ := ∏ a ∈ l.support, (1 - eOf a)
      have heProd_not : eProd ∉ m := by
        intro hmem
        obtain ⟨a, ha_s, ha_mem⟩ := hm.isPrime.prod_mem_iff.mp hmem
        have hea : eOf a ∈ m :=
          (RingHom.IsZariskian.mem_maximal_iff_idempotent
            (heOf_spec a).2.1 (heOf_spec a).2.2).mp (hs_sub a ha_s)
        exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using m.add_mem ha_mem hea)
          isUnit_one)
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
        have hdvd : (1 - eOf a) ∣ eProd := Finset.dvd_prod_of_mem _ ha
        obtain ⟨d, hd⟩ := hdvd
        have hJ_R : eProd * a ∈ Ideal.jacobson (⊥ : Ideal H₁) := by
          rw [hd, mul_right_comm]
          exact Ideal.mul_mem_right d _ (heOf_spec a).2.2
        rwa [← hJ_preimage, Ideal.mem_comap] at hJ_R
      have heProd_jac : eProd ∈ Ideal.jacobson (⊥ : Ideal H₁) := by
        rwa [← hJ_preimage, Ideal.mem_comap]
      exact heProd_not (RingHom.IsZariskian.mem_maximal_of_mem_jacobson_bot heProd_jac)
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
      obtain ⟨e, he_idem, he_span, hker⟩ := hf₂.isZariskian.exists_idempotent_mul_mem_jacobson t
      have he_not : e ∉ n :=
        mt (RingHom.IsZariskian.mem_maximal_iff_idempotent he_span hker).mpr ht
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
      obtain ⟨e, he_idem, he_span, hker⟩ := hf₂.isZariskian.exists_idempotent_mul_mem_jacobson t
      have he_not : e ∉ n :=
        mt (RingHom.IsZariskian.mem_maximal_iff_idempotent he_span hker).mpr ht
      obtain ⟨s, ⟨-, hΦs⟩, -⟩ := hidem_bij e he_idem
      have hs_not : s ∉ m := by
        rw [← hn_comap, Ideal.mem_comap, hΦs]; exact he_not
      rw [Ideal.mem_span_singleton] at he_span
      obtain ⟨c, hct⟩ := he_span
      refine ⟨⟨s, hs_not⟩, ?_⟩
      change Φ s * x = Φ s * y
      rw [hΦs, hct, mul_comm t c, mul_assoc, mul_assoc, htxy]
  have : ∀ (m : Ideal H₁) [m.IsMaximal], IsLocalizedModule m.primeCompl (g_loc m) :=
    fun m _ ↦ hloc_n m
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
    have : IsWStrictlyLocalRing H₁ := hf₁.isWStrictlyLocalRing
    have hbij_olivier_aux :
        ∀ (m' : Ideal H₁) [m'.IsMaximal] (hm' : n.comap Φ = m'),
          Function.Bijective (Localization.localRingHom m' n Φ hm'.symm) := by
      rintro m' hm' rfl
      have : IsStrictlyHenselianLocalRing (Localization.AtPrime (n.comap (algebraMap H₁ H₂))) :=
        IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization _
      exact Algebra.WeaklyEtale.bijective_localRingHom_of_isStrictlyHenselianLocalRing n
    have hbij_olivier :
        Function.Bijective (Localization.localRingHom m n Φ hn_comap.symm) :=
      hbij_olivier_aux m hn_comap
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
    exact hbij_olivier
  exact @bijective_of_isLocalized_maximal H₁ H₁ H₂ _ _ _ _ _
    (fun m _ ↦ Localization.AtPrime m) _ _
    (fun m _ ↦ Algebra.linearMap H₁ (Localization.AtPrime m)) _
    (fun m _ ↦ Localization.AtPrime (hex_max m).choose) _ _
    g_loc (fun m _ ↦ hloc_n m)
    (Algebra.linearMap H₁ H₂)
    hbij_loc

end RingHom.IsHenselian

namespace HenselizationAlong

section WeaklyEtaleFactorization

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- **Invariance of generalized Henselization under weakly étale base change**: for any weakly
étale algebra `R → S` and any algebra `S → ∏_{i : I} K_i` into a product of algebraically closed
fields, the canonical functorial map `H_{etale}(R → ∏ K_i) → H_{etale}(S → ∏ K_i)` is
**bijective**. -/
theorem bijective_map_of_weaklyEtale [Algebra.WeaklyEtale R S]
    {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
    [Algebra R (∀ i, K i)] [Algebra S (∀ i, K i)] [IsScalarTower R S (∀ i, K i)] :
    Function.Bijective (mapRingHom CommRingCat.etale.{u} R (∀ i, K i) S) := by
  let A := ∀ i, K i
  let Q : MorphismProperty CommRingCat.{u} := RingHom.toMorphismProperty RingHom.WeaklyEtale
  have hPQ : MorphismProperty.ind.{u} CommRingCat.etale.{u} ≤ Q := by
    intro X Y g hg
    have hg' : g.hom.IndEtale := (RingHom.IndEtale.iff_ind_etale g.hom).mpr hg
    algebraize [g.hom]
    have : Algebra.IndEtale X Y := hg'
    exact Algebra.IndEtale.weaklyEtale
  let φ : CategoryTheory.Arrow.mk (CommRingCat.ofHom (algebraMap R A)) ⟶
      CategoryTheory.Arrow.mk (CommRingCat.ofHom (algebraMap S A)) :=
    CategoryTheory.Arrow.homMk (CommRingCat.ofHom (algebraMap R S)) (𝟙 (CommRingCat.of A)) (by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun r ↦ (IsScalarTower.algebraMap_apply R S A r).symm)
  have : IsIso φ.right := inferInstanceAs (IsIso (𝟙 (CommRingCat.of A)))
  have hφL : Q φ.left := show (algebraMap R S).WeaklyEtale from
    RingHom.weaklyEtale_algebraMap_iff.mpr inferInstance
  have hΦ_we : (mapRingHom CommRingCat.etale.{u} R A S).WeaklyEtale :=
    MorphismProperty.henselizationMap_mem_of_mem.{u} CommRingCat.etale.{u} Q hPQ φ hφL
  exact (isHenselian_toBase R A).bijective_of_weaklyEtale (isHenselian_toBase S A) hΦ_we
    (toBase_comp_mapRingHom CommRingCat.etale.{u} R A S)

/-- **Stacks 097Z** (direct proof via `HenselizationAlong`): if `S` is a weakly étale `R`-algebra,
there exists a faithfully flat, ind-étale `S`-algebra `T` that is ind-étale over `R`. -/
@[stacks 097Z]
theorem exists_indEtale_of_weaklyEtale [Algebra.WeaklyEtale R S] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra S T) (_ : IsScalarTower R S T),
      Algebra.IndEtale S T ∧ Module.FaithfullyFlat S T ∧ Algebra.IndEtale R T := by
  let (q : PrimeSpectrum S) : Algebra R q.asIdeal.ResidueField :=
    Algebra.compHom q.asIdeal.ResidueField (algebraMap R S)
  have (q : PrimeSpectrum S) : IsScalarTower R S q.asIdeal.ResidueField :=
    .of_algebraMap_eq' rfl
  let A := ∀ q : PrimeSpectrum S, AlgebraicClosure q.asIdeal.ResidueField
  let T := WContractibleCover S
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  have hbij := bijective_map_of_weaklyEtale R S
    (fun q : PrimeSpectrum S ↦ AlgebraicClosure q.asIdeal.ResidueField)
  let e : HenselizationAlong CommRingCat.etale.{u} R A ≃ₐ[R] T :=
    AlgEquiv.ofBijective
      { toRingHom := mapRingHom CommRingCat.etale.{u} R A S
        commutes' := fun r ↦ mapRingHom_algebraMap CommRingCat.etale.{u} R A S r } hbij
  have : Algebra.IndEtale R T := by
    rw [← RingHom.IndEtale.algebraMap_iff]
    have h1 : (algebraMap R (HenselizationAlong CommRingCat.etale.{u} R A)).IndEtale :=
      (RingHom.IndEtale.algebraMap_iff R _).mpr inferInstance
    have h2 : e.toRingHom.IndEtale := by
      let := e.toRingHom.toAlgebra
      have : Algebra.IsLocalIso _ T :=
        RingHom.IsLocalIso.of_bijective (f := e.toRingHom) e.bijective
      exact (RingHom.IndEtale.algebraMap_iff _ T).mpr inferInstance
    have hcomp : e.toRingHom.comp (algebraMap R (HenselizationAlong CommRingCat.etale.{u} R A)) =
        algebraMap R T := by
      ext r
      exact e.commutes r
    rw [← hcomp]
    exact RingHom.IndEtale.comp h2 h1
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end WeaklyEtaleFactorization

end HenselizationAlong


end

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- **Stacks 097Z** (blueprint `thm:weakly-etale-ind-etale`): if `S` is a weakly étale
`R`-algebra, there exists a faithfully flat, ind-étale `S`-algebra `T` such that `T` is an
ind-étale `R`-algebra. -/
@[stacks 097Z]
theorem Algebra.WeaklyEtale.exists_indEtale [Algebra.WeaklyEtale R S] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra S T) (_ : IsScalarTower R S T),
      Algebra.IndEtale S T ∧ Module.FaithfullyFlat S T ∧ Algebra.IndEtale R T :=
  HenselizationAlong.exists_indEtale_of_weaklyEtale R S

/-- If `S` is a weakly étale `R`-algebra, there exists a faithfully flat, ind-étale `S`-algebra `T`
such that `T` is an ind-étale `R`-algebra. -/
theorem RingHom.WeaklyEtale.exists_indEtale_comp {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.WeaklyEtale) :
    ∃ (T : Type u) (_ : CommRing T) (g : S →+* T),
      g.IndEtale ∧ g.FaithfullyFlat ∧ (g.comp f).IndEtale := by
  algebraize [f]
  obtain ⟨T, _, _, _, _, h₁, h₂, h₃⟩ := Algebra.WeaklyEtale.exists_indEtale R S
  refine ⟨T, inferInstance, algebraMap S T, ?_, ?_, ?_⟩
  · rwa [IndEtale.algebraMap_iff]
  · rwa [faithfullyFlat_algebraMap_iff]
  · rwa [← RingHom.algebraMap_toAlgebra f, ← IsScalarTower.algebraMap_eq, IndEtale.algebraMap_iff]
