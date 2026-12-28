import Proetale.Algebra.Bijective
import Proetale.Algebra.IntegralLocal
import Proetale.Algebra.WeaklyEtaleField
import Proetale.Mathlib.RingTheory.Henselian

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S]

open TensorProduct

/- In the declarations below that deal with residue fields of primes of the fibre ring
`κ(p) ⊗[R] S`, we locally disable the functorial algebra structure on residue fields of local
homomorphisms of local rings in favour of the generic one, so that the algebra structure of
`κ(p)` on these residue fields agrees with the one used in
`Algebra.IndEtale.exists_isIdempotentElem_tensorProduct_of_residueField_ne`. -/

namespace Algebra.WeaklyEtale

variable [Algebra R S] [IsLocalHom (algebraMap R S)]

section

variable [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)] [WeaklyEtale R S]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance searches on tensor products with the integral closure of `R` in `L` unfold long
-- chains of subalgebra and tensor product instances and exceed the default heartbeat limits.
set_option maxHeartbeats 1600000 in
-- Elaboration unfolds the same long instance chains as the instance searches.
/-- If `R → S` is a local homomorphism of local rings, `R` is strictly henselian and `S` is
weakly-étale over `R`, then for any algebraic field extension `L` of `κ(p)` the
tensorproduct `L ⊗[R] S` has no nontrivial idempotent elements. -/
lemma eq_of_isIdempotentElem (p : Ideal R) [p.IsPrime] (L : Type u) [Field L]
    [Algebra p.ResidueField L] [Algebra R L] [Algebra.IsAlgebraic p.ResidueField L]
    [IsScalarTower R p.ResidueField L] {e : L ⊗[R] S} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  -- Let `R'` be the integral closure of `R` (equivalently, of `R ⧸ p`) in `L`.
  let R' : Subalgebra R L := integralClosure R L
  have : Algebra.IsIntegral R R' := inferInstanceAs (Algebra.IsIntegral R (integralClosure R L))
  have : IsDomain R' := inferInstanceAs (IsDomain (integralClosure R L))
  have : IsIntegrallyClosedIn R' L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure R L) L)
  -- `R'` is local with residue field algebraic, hence purely inseparable, over that of `R`.
  have hRloc : IsLocalRing R' :=
    IsLocalRing.of_henselianLocalRing_of_isIntegral_of_isDomain (R := R)
  have hlochom : IsLocalHom (algebraMap R R') :=
    ((IsLocalRing.local_hom_tfae (algebraMap R R')).out 1 5).mpr
      (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R R')
          Algebra.IsIntegral.isIntegral _))
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R') :=
    Algebra.IsAlgebraic.residueField_of_isIntegral
  -- Hence `R' ⊗[R] S` is a local ring.
  have hloc : IsLocalRing (R' ⊗[R] S) :=
    Algebra.isLocalRing_tensorProduct_of_isPurelyInseparable_residueField R R' S
      (Or.inl inferInstance)
  -- `L` is algebraic over `R'`, by clearing denominators via `κ(p) = Frac(R ⧸ p)`.
  let : Algebra (R ⧸ p) L :=
    ((algebraMap p.ResidueField L).comp (algebraMap (R ⧸ p) p.ResidueField)).toAlgebra
  have : IsScalarTower (R ⧸ p) p.ResidueField L := .of_algebraMap_eq' rfl
  have hker : ∀ a ∈ p, algebraMap R R' a = 0 := fun a ha ↦ Subtype.ext <| by
    change algebraMap R L a = 0
    rw [IsScalarTower.algebraMap_apply R p.ResidueField L,
      Ideal.algebraMap_residueField_eq_zero.mpr ha, map_zero]
  let : Algebra (R ⧸ p) R' := (Ideal.Quotient.lift p (algebraMap R R') hker).toAlgebra
  have : IsScalarTower (R ⧸ p) R' L := .of_algebraMap_eq fun a ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change algebraMap p.ResidueField L (algebraMap (R ⧸ p) p.ResidueField
      (Ideal.Quotient.mk p a)) =
      algebraMap R' L (Ideal.Quotient.lift p (algebraMap R R') hker (Ideal.Quotient.mk p a))
    rw [Ideal.Quotient.lift_mk, Ideal.algebraMap_quotient_residueField_mk,
      ← IsScalarTower.algebraMap_apply R p.ResidueField L,
      ← IsScalarTower.algebraMap_apply R R' L]
  have hinj : Function.Injective (algebraMap (R ⧸ p) R') := by
    have h2 : Function.Injective (algebraMap (R ⧸ p) L) := by
      change Function.Injective
        ⇑((algebraMap p.ResidueField L).comp (algebraMap (R ⧸ p) p.ResidueField))
      rw [RingHom.coe_comp]
      exact (RingHom.injective _).comp p.injective_algebraMap_quotient_residueField
    rw [IsScalarTower.algebraMap_eq (R ⧸ p) R' L, RingHom.coe_comp] at h2
    exact h2.of_comp
  have : Algebra.IsAlgebraic R' L :=
    ⟨fun x ↦ ((IsFractionRing.isAlgebraic_iff (R ⧸ p) p.ResidueField L).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)).extendScalars hinj⟩
  have : FaithfulSMul R' L :=
    (faithfulSMul_iff_algebraMap_injective R' L).mpr Subtype.val_injective
  -- By Stacks 092W, `R' ⊗[R] S` is integrally closed in `(R' ⊗[R] S) ⊗[R'] L ≅ L ⊗[R] S`.
  have hic : IsIntegrallyClosedIn (R' ⊗[R] S) ((R' ⊗[R] S) ⊗[R'] L) :=
    Algebra.WeaklyEtale.isIntegrallyClosedIn_tensorProduct R' (R' ⊗[R] S) L
  let ψ : ((R' ⊗[R] S) ⊗[R'] L) ≃ₐ[R'] (L ⊗[R] S) :=
    (Algebra.TensorProduct.comm R' (R' ⊗[R] S) L).trans
      (Algebra.TensorProduct.cancelBaseChange R R' R' L S)
  -- The idempotent `e` is integral over `R' ⊗[R] S`, so it comes from this local ring.
  have he' : IsIdempotentElem (ψ.symm e) := he.map ψ.symm
  obtain ⟨b, hb⟩ : ∃ b, algebraMap (R' ⊗[R] S) ((R' ⊗[R] S) ⊗[R'] L) b = ψ.symm e := by
    rw [← IsIntegrallyClosedIn.isIntegral_iff]
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
    · rw [Polynomial.degree_X]
      norm_num
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_two, he',
        sub_self]
  have hbinj : Function.Injective (algebraMap (R' ⊗[R] S) ((R' ⊗[R] S) ⊗[R'] L)) :=
    hic.algebraMap_injective
  have hbidem : IsIdempotentElem b := by
    apply hbinj
    rw [map_mul, hb]
    exact he'
  -- A local ring has no nontrivial idempotents.
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self b with hu | hu
  · right
    have hb1 : b = 1 := hu.mul_left_cancel (by rw [mul_one]; exact hbidem)
    rw [← ψ.apply_symm_apply e, ← hb, hb1, map_one, map_one]
  · left
    have hb0 : b = 0 :=
      hu.mul_right_cancel (by rw [zero_mul, mul_sub, mul_one, hbidem, sub_self])
    rw [← ψ.apply_symm_apply e, ← hb, hb0, map_zero, map_zero]

attribute [-instance] IsLocalRing.ResidueField.instAlgebra in
/-- If `R → S` is a local homomorphism of local rings, `R` is henselian with separably
closed residue field and `S` is weakly étale over `R`, the fibre rings of `R → S` have a
single prime. -/
lemma subsingleton_primeSpectrum_fiber (p : Ideal R) [p.IsPrime] :
    Subsingleton (PrimeSpectrum (p.Fiber S)) := by
  have hind : IndEtale p.ResidueField (p.Fiber S) := indEtale_field p.ResidueField (p.Fiber S)
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨e, he, h0, h1⟩ := IndEtale.exists_isIdempotentElem_of_two_primes
    (K := p.ResidueField) (q₁ := q₁.asIdeal) (q₂ := q₂.asIdeal)
    fun h ↦ hne (PrimeSpectrum.ext h)
  rcases eq_of_isIdempotentElem p p.ResidueField he with h' | h'
  · exact h0 h'
  · exact h1 h'

set_option synthInstance.maxHeartbeats 400000 in
-- Instance searches on tensor products with residue fields of primes of the fibre ring
-- unfold long quotient/localization chains and exceed the default heartbeat limits.
set_option maxHeartbeats 1600000 in
-- Elaboration unfolds the same long quotient/localization chains as the instance searches.
attribute [-instance] IsLocalRing.ResidueField.instAlgebra in
/-- If `R → S` is a local homomorphism of local rings, `R` is henselian with separably
closed residue field and `S` is weakly étale over `R`, the residue field extensions of the
fibre rings of `R → S` are trivial. -/
lemma bijective_algebraMap_residueField_fiber (p : Ideal R) [p.IsPrime]
    (q : Ideal (p.Fiber S)) [q.IsPrime] :
    Function.Bijective (algebraMap p.ResidueField q.ResidueField) := by
  have hind : IndEtale p.ResidueField (p.Fiber S) := indEtale_field p.ResidueField (p.Fiber S)
  by_contra h
  obtain ⟨e, he, h0, h1⟩ := IndEtale.exists_isIdempotentElem_tensorProduct_of_residueField_ne q h
  have habs : Ring.AbsolutelyFlat (p.Fiber S) :=
    .of_flat_lmul' p.ResidueField (p.Fiber S) (flat_lmul' p.ResidueField (p.Fiber S))
  have htfae : Ring.AbsolutelyFlat (p.Fiber S) ↔
      IsReduced (p.Fiber S) ∧ ∀ P : Ideal (p.Fiber S), P.IsPrime → P.IsMaximal :=
    (Ring.AbsolutelyFlat.tfae (p.Fiber S)).out 1 2
  have hmax : q.IsMaximal := (htfae.mp habs).2 q inferInstance
  have hsurj : Function.Surjective (algebraMap (p.Fiber S) q.ResidueField) := by
    rw [IsScalarTower.algebraMap_eq (p.Fiber S) (p.Fiber S ⧸ q) q.ResidueField]
    exact (Ideal.bijective_algebraMap_quotient_residueField q).surjective.comp
      Ideal.Quotient.mk_surjective
  have hsep : Algebra.IsSeparable p.ResidueField q.ResidueField := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hsurj y
    exact IndEtale.isSeparable_of_algHom_to_isLocalRing p.ResidueField q.ResidueField
      (IsScalarTower.toAlgHom p.ResidueField (p.Fiber S) q.ResidueField) b
  have halg : Algebra.IsAlgebraic p.ResidueField q.ResidueField :=
    Algebra.IsSeparable.isAlgebraic p.ResidueField q.ResidueField
  have htower : IsScalarTower R p.ResidueField q.ResidueField :=
    .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R (p.Fiber S) q.ResidueField,
        IsScalarTower.algebraMap_apply R p.ResidueField (p.Fiber S),
        ← IsScalarTower.algebraMap_apply p.ResidueField (p.Fiber S) q.ResidueField]
  let φ := Algebra.TensorProduct.cancelBaseChange R p.ResidueField q.ResidueField
    q.ResidueField S
  rcases eq_of_isIdempotentElem p q.ResidueField (he.map φ) with h' | h'
  · exact h0 ((map_eq_zero_iff φ φ.injective).mp h')
  · exact h1 ((map_eq_one_iff φ φ.injective).mp h')

end

attribute [-instance] IsLocalRing.ResidueField.instAlgebra in
/-- If `R → S` is a local homomorphism of local rings, `R` is strictly henselian and `S` is
weakly-étale over `R`, then `R → S` is an isomorphism. -/
lemma bijective_of_henselianLocalRing [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [Algebra.WeaklyEtale R S] :
    Function.Bijective (algebraMap R S) := by
  have hff : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  refine bijective_algebraMap_of_bijective_residueFieldMap
    ⟨fun q₁ q₂ hq ↦ ?_, PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩ ?_
  · -- Injectivity of `Spec S → Spec R`: the fibres of `Spec S → Spec R` have a single point.
    have hsub : Subsingleton
        (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
          {PrimeSpectrum.comap (algebraMap R S) q₁} : Set (PrimeSpectrum S)) :=
      have := subsingleton_primeSpectrum_fiber (S := S)
        (PrimeSpectrum.comap (algebraMap R S) q₁).asIdeal
      (PrimeSpectrum.preimageEquivFiber R S _).subsingleton
    exact congrArg Subtype.val (Subsingleton.elim (h := hsub) ⟨q₁, rfl⟩ ⟨q₂, hq.symm⟩)
  · -- Triviality of the residue field extensions, via the corresponding prime of the fibre.
    intro p hp q hq hlies
    have hQ : PrimeSpectrum.comap (algebraMap R S) ⟨q, hq⟩ = (⟨p, hp⟩ : PrimeSpectrum R) :=
      PrimeSpectrum.ext hlies.over.symm
    set q' : PrimeSpectrum (p.Fiber S) :=
      PrimeSpectrum.preimageEquivFiber R S ⟨p, hp⟩ ⟨⟨q, hq⟩, hQ⟩ with hq'def
    have hcomap : q'.asIdeal.comap
        (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField)
          (B := S)).toRingHom = q := by
      have h1 := (PrimeSpectrum.preimageEquivFiber R S ⟨p, hp⟩).symm_apply_apply ⟨⟨q, hq⟩, hQ⟩
      have h2 : PrimeSpectrum.comap Algebra.TensorProduct.includeRight.toRingHom q'
          = (⟨q, hq⟩ : PrimeSpectrum S) := congrArg Subtype.val h1
      exact congrArg PrimeSpectrum.asIdeal h2
    have hbij := bijective_algebraMap_residueField_fiber (S := S) p q'.asIdeal
    have htri : (Ideal.ResidueField.map q q'.asIdeal
          Algebra.TensorProduct.includeRight.toRingHom hcomap.symm).comp
        (Ideal.ResidueField.map p q (algebraMap R S) hlies.over) =
        algebraMap p.ResidueField q'.asIdeal.ResidueField := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (R ⧸ p))
      rw [← RingHom.cancel_right (Ideal.Quotient.mk_surjective (I := p))]
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply,
        Ideal.algebraMap_quotient_residueField_mk, Ideal.ResidueField.map_algebraMap,
        AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass, AlgHom.commutes]
      rw [← IsScalarTower.algebraMap_apply R (p.Fiber S) q'.asIdeal.ResidueField,
        ← IsScalarTower.algebraMap_apply R p.ResidueField q'.asIdeal.ResidueField]
    refine ⟨RingHom.injective _, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij.surjective (Ideal.ResidueField.map q q'.asIdeal
      Algebra.TensorProduct.includeRight.toRingHom hcomap.symm y)
    refine ⟨x, RingHom.injective (Ideal.ResidueField.map q q'.asIdeal
      Algebra.TensorProduct.includeRight.toRingHom hcomap.symm) ?_⟩
    rw [← hx, ← htri, RingHom.comp_apply]

/-- If `R → S` is a local homomorphism of local rings, `R` is strictly henselian and `S` is
weakly étale over `R`, then `R → S` is an isomorphism. -/
lemma bijective_of_isStrictlyHenselianLocalRing [IsStrictlyHenselianLocalRing R]
    [Algebra.WeaklyEtale R S] :
    Function.Bijective (algebraMap R S) :=
  bijective_of_henselianLocalRing

end Algebra.WeaklyEtale

section LocalizationBase

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]

/-- Weak étaleness descends along a localization of the base: if `B` is weakly étale over `A`
and `B` is an algebra over a localization `A'` of `A`, then `B` is weakly étale over `A'`. -/
theorem Algebra.WeaklyEtale.localization_base (M : Submonoid A) [Algebra A A']
    [IsLocalization M A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B]
    [Algebra.WeaklyEtale A B] : Algebra.WeaklyEtale A' B where
  flat := (Module.flat_iff_of_isLocalization (S := A') (p := M) (M := B)).mpr inferInstance
  flat_lmul' := by
    have hcompat : TensorProduct.CompatibleSMul A A' B B :=
      IsLocalization.tensorProduct_compatibleSMul M A' B B
    let e : B ⊗[A'] B ≃ₐ[A'] B ⊗[A] B :=
      Algebra.TensorProduct.equivOfCompatibleSMul A A' A' B B
    have key : (Algebra.TensorProduct.lmul' A' (S := B)).toRingHom =
        (Algebra.TensorProduct.lmul' A (S := B)).toRingHom.comp (e : B ⊗[A'] B →+* B ⊗[A] B) := by
      refine RingHom.ext fun x ↦ ?_
      induction x with
      | tmul a b =>
        simp only [AlgHom.toRingHom_eq_ofClass, RingHom.coe_comp, RingHom.coe_ofClass,
          Function.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul]
        change a * b = Algebra.TensorProduct.lmul' A (a ⊗ₜ[A] b)
        rw [Algebra.TensorProduct.lmul'_apply_tmul]
      | add x y hx hy => simp_all [map_add]
    change (Algebra.TensorProduct.lmul' A' (S := B)).toRingHom.Flat
    rw [key]
    exact RingHom.Flat.comp (.of_bijective e.bijective) (Algebra.WeaklyEtale.flat_lmul' A B)

end LocalizationBase

section LocalizationLocalization

variable {B : Type u} [CommRing B]

/-- Localizing a localization of `B` at a prime lying over the prime `q` of `B` gives the
localization of `B` at `q`: the canonical map is bijective. -/
theorem Localization.bijective_localRingHom_algebraMap_of_comap_eq (M : Submonoid B)
    (q₁ : Ideal (Localization M)) [q₁.IsPrime] (q : Ideal B) [q.IsPrime]
    (hq : q = q₁.comap (algebraMap B (Localization M))) :
    Function.Bijective
      (Localization.localRingHom q q₁ (algebraMap B (Localization M)) hq) := by
  subst hq
  -- `Localization.AtPrime q₁` is an `AtPrime` localization of `B` itself.
  have : IsLocalization.AtPrime (Localization.AtPrime q₁)
      (q₁.comap (algebraMap B (Localization M))) :=
    IsLocalization.isLocalization_atPrime_localization_atPrime M q₁
  set q := q₁.comap (algebraMap B (Localization M))
  -- The canonical comparison `AlgEquiv` between the two `AtPrime q` localizations.
  let e := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
    (Localization.AtPrime q₁)
  have he : Localization.localRingHom q q₁ (algebraMap B (Localization M)) rfl =
      (e : Localization.AtPrime q →+* Localization.AtPrime q₁) := by
    apply IsLocalization.ringHom_ext q.primeCompl
    refine RingHom.ext fun b ↦ ?_
    simp [Localization.localRingHom_to_map, e, ← IsScalarTower.algebraMap_apply]
  rw [he]
  exact e.bijective

end LocalizationLocalization

section StrictlyHenselian

open IsLocalRing

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Blueprint `thm:ind-etale-strictly-henselian-localization-isom`, weakly étale version
(which covers the ind-étale case): if `A` is strictly henselian and `B` is weakly étale
over `A`, then for every prime `n` of `B` lying over the maximal ideal of `A` the canonical
map `A → B_n` is bijective. -/
theorem Algebra.WeaklyEtale.bijective_algebraMap_localization_atPrime
    [IsStrictlyHenselianLocalRing A] [Algebra.WeaklyEtale A B] (n : Ideal B) [n.IsPrime]
    (hn : n.comap (algebraMap A B) = maximalIdeal A) :
    Function.Bijective (algebraMap A (Localization.AtPrime n)) := by
  have : Algebra.WeaklyEtale B (Localization.AtPrime n) :=
    .of_isLocalization B n.primeCompl _
  have : Algebra.WeaklyEtale A (Localization.AtPrime n) := .trans A B _
  have : IsLocalHom (algebraMap A (Localization.AtPrime n)) := by
    apply ((IsLocalRing.local_hom_tfae (algebraMap A (Localization.AtPrime n))).out 1 5).mpr
    rw [IsScalarTower.algebraMap_eq A B (Localization.AtPrime n), ← Ideal.comap_comap,
      show (IsLocalRing.maximalIdeal (Localization.AtPrime n)).comap
          (algebraMap B (Localization.AtPrime n)) = n from
        Localization.AtPrime.under_maximalIdeal, hn]
  exact Algebra.WeaklyEtale.bijective_of_isStrictlyHenselianLocalRing

/-- The stalkwise version of
`Algebra.WeaklyEtale.bijective_algebraMap_localization_atPrime`: for a weakly étale
algebra `B` over `A` and a prime `n` of `B` such that the localization of `A` at `n ∩ A` is
strictly henselian, the stalk map `A_{n ∩ A} → B_n` is bijective. -/
theorem Algebra.WeaklyEtale.bijective_localRingHom_of_isStrictlyHenselianLocalRing
    [Algebra.WeaklyEtale A B] (n : Ideal B) [n.IsPrime]
    [IsStrictlyHenselianLocalRing (Localization.AtPrime (n.comap (algebraMap A B)))] :
    Function.Bijective
      (Localization.localRingHom (n.comap (algebraMap A B)) n (algebraMap A B) rfl) := by
  have : (n.comap (algebraMap A B)).IsPrime := ‹n.IsPrime›.comap (algebraMap A B)
  set m := n.comap (algebraMap A B) with hm
  set A' := Localization.AtPrime m with hA'
  set L := Localization.AtPrime n with hLdef
  let : Algebra A' L := (Localization.localRingHom m n (algebraMap A B) rfl).toAlgebra
  have : IsScalarTower A A' L := .of_algebraMap_eq fun a ↦ by
    change algebraMap A L a = Localization.localRingHom m n (algebraMap A B) rfl
      (algebraMap A A' a)
    rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  have : Algebra.WeaklyEtale B L := .of_isLocalization B n.primeCompl _
  have : Algebra.WeaklyEtale A L := .trans A B _
  have : Algebra.WeaklyEtale A' L := .localization_base m.primeCompl
  have : IsLocalHom (algebraMap A' L) :=
    Localization.isLocalHom_localRingHom m n (algebraMap A B) rfl
  exact Algebra.WeaklyEtale.bijective_of_isStrictlyHenselianLocalRing

/-- A weakly étale algebra `B` over `A` is bijective on stalks as soon as every prime of `B` is
contained in a prime `n` for which the localization of `A` at `n ∩ A` is strictly henselian.

This is the key step of the blueprint lemma
`thm:ind-etale-plus-c-has-retraction-if-w-contractible`: the stalk maps at such primes `n` are
bijective, and stalk maps at smaller primes are further localizations of these. -/
theorem Algebra.WeaklyEtale.bijectiveOnStalks [Algebra.WeaklyEtale A B]
    (hmax : ∀ (q : Ideal B) [q.IsPrime], ∃ (n : Ideal B) (hn : n.IsPrime), q ≤ n ∧
      (letI := hn
       letI : (n.comap (algebraMap A B)).IsPrime := hn.comap (algebraMap A B)
       IsStrictlyHenselianLocalRing (Localization.AtPrime (n.comap (algebraMap A B))))) :
    Algebra.BijectiveOnStalks A B := by
  constructor
  intro q hq
  obtain ⟨n, hn, hqn, hsh⟩ := hmax q
  have := hn
  have : (n.comap (algebraMap A B)).IsPrime := hn.comap (algebraMap A B)
  have : IsStrictlyHenselianLocalRing (Localization.AtPrime (n.comap (algebraMap A B))) := hsh
  set f := algebraMap A B
  set p := q.comap f
  set m := n.comap f
  set A' := Localization.AtPrime m with hA'
  set L := Localization.AtPrime n with hL
  set ψ := Localization.localRingHom m n f rfl with hψ
  have hψbij : Function.Bijective ψ :=
    Algebra.WeaklyEtale.bijective_localRingHom_of_isStrictlyHenselianLocalRing n
  -- The prime of `L` lying over `q`.
  have hdisj : Disjoint (n.primeCompl : Set B) (q : Set B) := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    exact hx1 (hqn hx2)
  set q₁ : Ideal L := q.map (algebraMap B L) with hq₁def
  have hq₁prime : q₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint n.primeCompl L q hq hdisj
  have hq₁comap : q₁.comap (algebraMap B L) = q :=
    IsLocalization.under_map_of_isPrime_disjoint n.primeCompl L hq hdisj
  -- The prime of `A'` lying over `p`.
  set p₁ : Ideal A' := q₁.comap ψ with hp₁def
  have hp₁prime : p₁.IsPrime := hq₁prime.comap ψ
  -- The two composites `A → L` agree.
  have hcomm : ψ.comp (algebraMap A A') = (algebraMap B L).comp f := by
    refine RingHom.ext fun a ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    exact Localization.localRingHom_to_map m n f rfl a
  have hp₁comap : p₁.comap (algebraMap A A') = p := by
    rw [hp₁def, Ideal.comap_comap, hcomm, ← Ideal.comap_comap, hq₁comap]
  -- Decompose the localization of the composite in two ways.
  have hcomp₁ : Localization.localRingHom p q₁ ((algebraMap B L).comp f)
        (by rw [← Ideal.comap_comap, hq₁comap]) =
      (Localization.localRingHom q q₁ (algebraMap B L) hq₁comap.symm).comp
        (Localization.localRingHom p q f rfl) :=
    Localization.localRingHom_comp p q q₁ f rfl (algebraMap B L) hq₁comap.symm
  have hcomp₂ : Localization.localRingHom p q₁ (ψ.comp (algebraMap A A'))
        (by rw [← Ideal.comap_comap, ← hp₁def, hp₁comap]) =
      (Localization.localRingHom p₁ q₁ ψ rfl).comp
        (Localization.localRingHom p p₁ (algebraMap A A') hp₁comap.symm) :=
    Localization.localRingHom_comp p p₁ q₁ (algebraMap A A') hp₁comap.symm ψ rfl
  -- The left-hand sides agree.
  have hlhs : Localization.localRingHom p q₁ ((algebraMap B L).comp f)
        (by rw [← Ideal.comap_comap, hq₁comap]) =
      Localization.localRingHom p q₁ (ψ.comp (algebraMap A A'))
        (by rw [← Ideal.comap_comap, ← hp₁def, hp₁comap]) := by
    apply Localization.localRingHom_unique
    intro x
    rw [Localization.localRingHom_to_map, hcomm]
  -- All the outer maps are bijective.
  have hb : Function.Bijective (Localization.localRingHom q q₁ (algebraMap B L) hq₁comap.symm) :=
    Localization.bijective_localRingHom_algebraMap_of_comap_eq n.primeCompl q₁ q hq₁comap.symm
  have hc : Function.Bijective
      (Localization.localRingHom p p₁ (algebraMap A A') hp₁comap.symm) :=
    Localization.bijective_localRingHom_algebraMap_of_comap_eq m.primeCompl p₁ p hp₁comap.symm
  have hd : Function.Bijective (Localization.localRingHom p₁ q₁ ψ rfl) := by
    have := (RingEquiv.ofBijective ψ hψbij).bijectiveOnStalks q₁
    exact this
  -- Two-out-of-three.
  have hcomposite : Function.Bijective
      ((Localization.localRingHom q q₁ (algebraMap B L) hq₁comap.symm).comp
        (Localization.localRingHom p q f rfl)) := by
    rw [← hcomp₁, hlhs, hcomp₂]
    exact hd.comp hc
  constructor
  · intro x y hxy
    refine hcomposite.injective ?_
    simp only [RingHom.comp_apply]
    exact congrArg _ hxy
  · intro y
    obtain ⟨x, hx⟩ := hcomposite.surjective
      (Localization.localRingHom q q₁ (algebraMap B L) hq₁comap.symm y)
    exact ⟨x, hb.injective hx⟩

end StrictlyHenselian
