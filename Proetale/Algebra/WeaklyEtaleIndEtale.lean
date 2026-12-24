/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Algebra.HenselizationAlong

/-!
# Weakly étale algebras are ind-étale locally ind-étale

In this file we prove Stacks 097Z (blueprint `thm:weakly-etale-ind-etale`):
if `R → S` is weakly étale, there exists a faithfully flat ind-étale `S → T`
such that `R → T` is ind-étale.

The proof uses the generalized Henselization along a product of algebraically closed fields
(`Proetale.Algebra.HenselizationAlong`): taking `A = ∏_{q ∈ Spec S} κ(q)̄`, the functorial map
`H_{etale}(R → A) → H_{etale}(S → A)` is bijective
(`HenselizationAlong.bijective_map_of_weaklyEtale`), so
`T = HenselizationAlong.WContractibleCover S` is faithfully flat and ind-étale over `S`
and ind-étale over `R`.
-/

universe u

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
