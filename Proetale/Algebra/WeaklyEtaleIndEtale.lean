/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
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
  refine hf₁.isZariskian.bijective_of_bijective_localRingHom hf₂.isZariskian hcomm fun n hn ↦ ?_
  let : Algebra H₁ H₂ := Φ.toAlgebra
  have : Algebra.WeaklyEtale H₁ H₂ := RingHom.weaklyEtale_algebraMap_iff.mp hΦ
  have : IsWStrictlyLocalRing H₁ := hf₁.isWStrictlyLocalRing
  have hmax : (n.comap Φ).IsMaximal := by
    have hclosed : PrimeSpectrum.comap Φ ⟨n, hn.isPrime⟩ ∈
        closedPoints (PrimeSpectrum H₁) := by
      rw [← hf₁.isZariskian.zeroLocus_jacobson_eq_closedPoints, PrimeSpectrum.mem_zeroLocus]
      intro x hx
      rw [SetLike.mem_coe, hf₁.isZariskian.jacobson_eq_ker, RingHom.mem_ker] at hx
      have hΦx : Φ x ∈ Ideal.jacobson (⊥ : Ideal H₂) := by
        rw [hf₂.isZariskian.jacobson_eq_ker, RingHom.mem_ker, ← RingHom.comp_apply, hcomm]
        exact hx
      exact RingHom.IsZariskian.mem_maximal_of_mem_jacobson_bot (m := n) hΦx
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨n.comap Φ, hn.isPrime.comap Φ⟩).mp
      hclosed
  have : IsStrictlyHenselianLocalRing (Localization.AtPrime (n.comap (algebraMap H₁ H₂))) :=
    IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization _
  exact Algebra.WeaklyEtale.bijective_localRingHom_of_isStrictlyHenselianLocalRing n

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
