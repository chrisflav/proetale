import Mathlib.Algebra.Algebra.Epi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Proetale.Algebra.WeaklyEtale

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

open TensorProduct

namespace Algebra

private lemma krullDimLE_zero_and_isLocalRing_tensorProduct (k : Type*) [Field k] (R : Type*)
    [CommRing R] [IsLocalRing R] [Algebra k R] [Ring.KrullDimLE 0 R]
    (h : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R))) :
    Ring.KrullDimLE 0 (R ⊗[k] R) ∧ IsLocalRing (R ⊗[k] R) := by
  have hnil : ∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x := fun x hx ↦
    (((Ring.krullDimLE_zero_and_isLocalRing_tfae R).out 1 3 rfl rfl).mp ⟨‹_›, ‹_›⟩ x).mpr
      ((IsLocalRing.mem_maximalIdeal x).mp hx)
  let φ : R ⊗[k] R →ₐ[k] IsLocalRing.ResidueField R :=
    Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R))
      (IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R))
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨r ⊗ₜ[k] 1, by simp [φ, IsLocalRing.ResidueField.algebraMap_eq]⟩
  have hker_max : (RingHom.ker φ.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ.toRingHom hφ_surj
  have hsplit : ∀ r : R, ∃ c : k, IsNilpotent (r - algebraMap k R c) := fun r ↦ by
    obtain ⟨c, hc⟩ := h.surjective (IsLocalRing.residue R r)
    refine ⟨c, hnil _ ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm.trans (IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R) c)
  have hall : ∀ x : R ⊗[k] R, ∃ c : k, x - algebraMap k (R ⊗[k] R) c ∈ nilradical (R ⊗[k] R) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r s =>
      obtain ⟨a, ha⟩ := hsplit r
      obtain ⟨b, hb⟩ := hsplit s
      refine ⟨a * b, ?_⟩
      have h1 : (r - algebraMap k R a) ⊗ₜ[k] s ∈ nilradical (R ⊗[k] R) := by
        obtain ⟨n, hn⟩ := ha
        refine mem_nilradical.mpr ⟨n, ?_⟩
        rw [Algebra.TensorProduct.tmul_pow, hn, TensorProduct.zero_tmul]
      have h2 : (algebraMap k R a) ⊗ₜ[k] (s - algebraMap k R b) ∈ nilradical (R ⊗[k] R) := by
        obtain ⟨n, hn⟩ := hb
        refine mem_nilradical.mpr ⟨n, ?_⟩
        rw [Algebra.TensorProduct.tmul_pow, hn, TensorProduct.tmul_zero]
      have heq : r ⊗ₜ[k] s - algebraMap k (R ⊗[k] R) (a * b) =
          (r - algebraMap k R a) ⊗ₜ[k] s +
            (algebraMap k R a) ⊗ₜ[k] (s - algebraMap k R b) := by
        rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_add_sub_cancel]
        congr 1
        rw [Algebra.TensorProduct.algebraMap_apply, mul_comm, map_mul, ← Algebra.smul_def,
          TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [heq]
      exact Ideal.add_mem _ h1 h2
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [map_add, show x + y - (algebraMap k (R ⊗[k] R) a + algebraMap k (R ⊗[k] R) b) =
        (x - algebraMap k (R ⊗[k] R) a) + (y - algebraMap k (R ⊗[k] R) b) by ring]
      exact Ideal.add_mem _ ha hb
  have hker_le : RingHom.ker φ.toRingHom ≤ nilradical (R ⊗[k] R) := by
    intro z hz
    obtain ⟨c, hc⟩ := hall z
    have hφc : algebraMap k (IsLocalRing.ResidueField R) c = 0 := by
      obtain ⟨n, hn⟩ := hc
      have hpow : (φ (z - algebraMap k (R ⊗[k] R) c)) ^ n = 0 := by
        rw [← map_pow, hn, map_zero]
      have hz0 : φ z = 0 := hz
      rw [map_sub, hz0, zero_sub, AlgHom.commutes] at hpow
      exact neg_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
    have hc0 : c = 0 := h.injective (hφc.trans (map_zero _).symm)
    simpa [hc0] using hc
  have hnil_max : (nilradical (R ⊗[k] R)).IsMaximal := by
    have hne : nilradical (R ⊗[k] R) ≠ ⊤ := fun htop ↦ by
      obtain ⟨n, hn⟩ := (Ideal.eq_top_iff_one _).mp htop
      have : (1 : IsLocalRing.ResidueField R) = 0 := by
        simpa using congrArg φ hn
      exact one_ne_zero this
    rwa [← hker_max.eq_of_le hne hker_le]
  exact ((Ring.krullDimLE_zero_and_isLocalRing_tfae (R ⊗[k] R)).out 4 1).mp hnil_max

lemma isLocalRing_tensorProduct_of_krullDimLE_zero (k : Type*) [Field k] (R : Type*)
    [CommRing R] [IsLocalRing R] [Algebra k R] [IsLocalHom (algebraMap k R)] [Ring.KrullDimLE 0 R]
    (h : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R))) :
    IsLocalRing (R ⊗[k] R) :=
  (krullDimLE_zero_and_isLocalRing_tensorProduct k R h).2

lemma krullDimLE_zero_tensorProduct_of_krullDimLE_zero (k : Type*) [Field k] (R : Type*)
    [CommRing R] [IsLocalRing R] [Algebra k R] [IsLocalHom (algebraMap k R)] [Ring.KrullDimLE 0 R]
    (h : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R))) :
    Ring.KrullDimLE 0 (R ⊗[k] R) :=
  (krullDimLE_zero_and_isLocalRing_tensorProduct k R h).1

/-- If all residue field extensions are trivial and the map on prime spectra is
bijective, the map `Spec S ⟶ Spec (S ⊗[R] S)` is bijective. -/
lemma bijective_comap_lmul'_of_bijective_of_bijective
    (hf : Function.Bijective (PrimeSpectrum.comap (algebraMap R S)))
    (h : ∀ (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p],
      Function.Bijective
        (IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S)
          ‹q.LiesOver p›.over))) :
    Function.Bijective (PrimeSpectrum.comap <| (TensorProduct.lmul' (S := S) R).toRingHom) := by
  set μ : S ⊗[R] S →+* S := (TensorProduct.lmul' (S := S) R).toRingHom with hμdef
  set ι₁ : S →+* S ⊗[R] S :=
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom with hι₁def
  set ι₂ : S →+* S ⊗[R] S :=
    (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toRingHom with hι₂def
  have hμι : μ.comp ι₁ = RingHom.id S := by
    ext s
    simp [hμdef, hι₁def]
  have hcommfun : ∀ r : R, ι₁ (algebraMap R S r) = ι₂ (algebraMap R S r) := fun r ↦
    ((Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).commutes r).trans
      ((Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).commutes r).symm
  have hcomm : ι₁.comp (algebraMap R S) = ι₂.comp (algebraMap R S) :=
    RingHom.ext fun r ↦ hcommfun r
  -- `Spec (lmul')` has the section `Spec (includeLeft)`, hence is injective.
  have hsec : ∀ z : PrimeSpectrum S,
      PrimeSpectrum.comap ι₁ (PrimeSpectrum.comap μ z) = z := by
    intro z
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, hμι,
      Ideal.comap_id]
  refine ⟨fun x y hxy ↦ by rw [← hsec x, ← hsec y, hxy], fun P ↦ ?_⟩
  -- For surjectivity, let `P` be a prime of `S ⊗[R] S`. Its two pullbacks to `S` agree,
  -- since `Spec S → Spec R` is injective.
  set q : Ideal S := P.asIdeal.comap ι₁ with hq₁
  have hq₂ : q = P.asIdeal.comap ι₂ := by
    have heq : PrimeSpectrum.comap (algebraMap R S) (PrimeSpectrum.comap ι₁ P) =
        PrimeSpectrum.comap (algebraMap R S) (PrimeSpectrum.comap ι₂ P) := by
      apply PrimeSpectrum.ext
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, hcomm]
    exact hq₁.trans (congrArg PrimeSpectrum.asIdeal (hf.injective heq))
  have hqprime : q.IsPrime := by rw [hq₁]; infer_instance
  set p : Ideal R := q.comap (algebraMap R S) with hp
  have : q.LiesOver p := ⟨hp⟩
  -- The two induced maps `κ(q) → κ(P)` agree, since both restrict to the same map on
  -- `κ(p)` and `κ(p) → κ(q)` is surjective.
  have hρ : Function.Bijective (Ideal.ResidueField.map p q (algebraMap R S) hp) := h p q
  have hcomp : (Ideal.ResidueField.map q P.asIdeal ι₁ hq₁).comp
        (Ideal.ResidueField.map p q (algebraMap R S) hp) =
      (Ideal.ResidueField.map q P.asIdeal ι₂ hq₂).comp
        (Ideal.ResidueField.map p q (algebraMap R S) hp) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (R ⧸ p))
    rw [← RingHom.cancel_right (Ideal.Quotient.mk_surjective (I := p))]
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply,
      Ideal.algebraMap_quotient_residueField_mk, Ideal.ResidueField.map_algebraMap]
    rw [hcommfun r]
  have hψ : Ideal.ResidueField.map q P.asIdeal ι₁ hq₁ =
      Ideal.ResidueField.map q P.asIdeal ι₂ hq₂ := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := hρ.surjective x
    exact congr($hcomp y)
  have hkey : ∀ s : S, algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₁ s) =
      algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₂ s) := by
    intro s
    rw [← Ideal.ResidueField.map_algebraMap q P.asIdeal ι₁ hq₁ s,
      ← Ideal.ResidueField.map_algebraMap q P.asIdeal ι₂ hq₂ s, hψ]
  -- Hence every element of `S ⊗[R] S` has the same image in `κ(P)` as the image of its
  -- product under `includeLeft`.
  have hχ : ∀ x : S ⊗[R] S, algebraMap (S ⊗[R] S) P.asIdeal.ResidueField x =
      algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₁ (μ x)) := by
    intro x
    induction x with
    | tmul s t =>
      calc algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (s ⊗ₜ[R] t)
          = algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₁ s) *
            algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₂ t) := by
            rw [← map_mul]
            congr 1
            simp [hι₁def, hι₂def]
        _ = algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₁ s) *
            algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₁ t) := by rw [hkey t]
        _ = algebraMap (S ⊗[R] S) P.asIdeal.ResidueField (ι₁ (μ (s ⊗ₜ[R] t))) := by
            rw [← map_mul, ← map_mul]
            congr 2
    | add x y hx hy => simp only [map_add, hx, hy]
  -- Conclude that `P` is the pullback of `q` along `lmul'`.
  refine ⟨PrimeSpectrum.comap ι₁ P, PrimeSpectrum.ext ?_⟩
  ext x
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  rw [← Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal) (x := ι₁ (μ x)),
    ← Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal) (x := x), ← hχ x]

/-- A flat surjective map `R → S` that is bijective on prime spectra is an isomorphism. -/
lemma bijective_of_bijective_of_flat [Module.Flat R S]
    (hf : Function.Bijective (PrimeSpectrum.comap (algebraMap R S)))
    (hf' : Function.Surjective (algebraMap R S)) :
    Function.Bijective (algebraMap R S) := by
  refine ⟨?_, hf'⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  have e : (R ⧸ RingHom.ker (algebraMap R S)) ≃ₐ[R] S :=
    AlgEquiv.ofCommutes (e := (algebraMap R S).quotientKerEquivOfSurjective hf') fun _ ↦ rfl
  have : (RingHom.ker (algebraMap R S)).Pure := Module.Flat.of_linearEquiv e.toLinearEquiv
  have : (⊥ : Ideal R).Pure := Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)
  rw [← Ideal.zeroLocus_inj_of_pure, PrimeSpectrum.zeroLocus_bot, Set.eq_univ_iff_forall]
  intro p
  obtain ⟨q, rfl⟩ := hf.surjective p
  rw [PrimeSpectrum.mem_zeroLocus]
  intro x hx
  rw [SetLike.mem_coe, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    RingHom.mem_ker.mp hx]
  exact q.asIdeal.zero_mem

/-- A faithfully flat epimorphism `R → S` is an isomorphism. -/
lemma bijective_of_faithfullyFlat_of_isEpi [Module.FaithfullyFlat R S] [Algebra.IsEpi R S] :
    Function.Bijective (algebraMap R S) := by
  refine ⟨FaithfulSMul.algebraMap_injective R S, ?_⟩
  have hinc : Function.Surjective fun s : S ↦ (s ⊗ₜ[R] 1 : S ⊗[R] S) := by
    intro x
    induction x using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      refine ⟨a * b, ?_⟩
      have hb : (1 : S) ⊗ₜ[R] b = b ⊗ₜ[R] 1 := (Algebra.isEpi_iff_forall_one_tmul_eq R S).mp
        inferInstance b
      have h1 : (a ⊗ₜ[R] (1 : S)) * ((1 : S) ⊗ₜ[R] b) = (a ⊗ₜ[R] (1 : S)) * (b ⊗ₜ[R] (1 : S)) :=
        congrArg _ hb
      simpa [Algebra.TensorProduct.tmul_mul_tmul] using h1.symm
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, _root_.TensorProduct.add_tmul a b 1⟩
  have hT : Function.Surjective ⇑(LinearMap.lTensor S (Algebra.linearMap R S)) := by
    intro y
    obtain ⟨s, rfl⟩ := hinc y
    exact ⟨s ⊗ₜ 1, by simp⟩
  exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S
    (Algebra.linearMap R S)).mp hT

/-- Let `R → S` be a weakly étale local homomorphism of local rings.  If for every prime
`p ⊂ R` there is a unique prime `q ⊂ S` lying over `p` and `κ(p) = κ(q)`, then `R → S` is
an isomorphism. -/
lemma WeaklyEtale.bijective_algebraMap_of_bijective_residueFieldMap
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] [Algebra.WeaklyEtale R S]
    (h : Function.Bijective (PrimeSpectrum.comap <| algebraMap R S))
    (hres : ∀ (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p],
      Function.Bijective
        (IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S)
          ‹q.LiesOver p›.over))) :
    Function.Bijective (algebraMap R S) := by
  have hff : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  have hμ : Function.Bijective (TensorProduct.lmul' (S := S) R) := by
    let : Algebra (S ⊗[R] S) S := (TensorProduct.lmul' (S := S) R).toRingHom.toAlgebra
    have : Module.Flat (S ⊗[R] S) S := WeaklyEtale.flat_lmul' R S
    have halg : algebraMap (S ⊗[R] S) S = (TensorProduct.lmul' (S := S) R).toRingHom :=
      RingHom.algebraMap_toAlgebra _
    have hsurj : Function.Surjective (algebraMap (S ⊗[R] S) S) := by
      rw [halg]
      exact fun s ↦ ⟨s ⊗ₜ 1, by simp [TensorProduct.lmul'_apply_tmul]⟩
    have := bijective_of_bijective_of_flat (R := S ⊗[R] S) (S := S)
      (by rw [halg]; exact bijective_comap_lmul'_of_bijective_of_bijective h hres) hsurj
    rwa [halg] at this
  have : Algebra.IsEpi R S :=
    (Algebra.isEpi_iff_forall_one_tmul_eq R S).mpr fun s ↦ hμ.injective (by simp)
  exact bijective_of_faithfullyFlat_of_isEpi

end Algebra
