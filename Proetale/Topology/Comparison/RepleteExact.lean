/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Proetale.Replete.Abelian
import Proetale.Topology.Comparison.WeaklyContractible

/-!
# Repleteness and AB4* exactness of pro-étale abelian sheaves

Since the category of abelian pro-étale sheaves on a scheme `S` has enough projectives
(`AlgebraicGeometry.Scheme.ProEt.enoughProjectives`), the general categorical results in
`Proetale.Replete.WeaklyContractible` immediately yield:

- `AlgebraicGeometry.Scheme.ProEt.hasExactLimitsOfShape_discrete`: products of abelian
  pro-étale sheaves are exact (AB4*; BS, Proposition 3.1.9; blueprint
  `prop:replete-products-exact`).
- `AlgebraicGeometry.Scheme.ProEt.isReplete`: the category of abelian pro-étale sheaves
  is replete (blueprint `prop:proet-replete`).

Exactness of sequential limits (`shortExact_limMap`) and of the Milnor telescope sequence
(`shortExact_telescope`, BS Proposition 3.1.10; blueprint `prop:lim-exact-replete`) then
follow immediately from the general theorems for replete abelian categories in
`Proetale.Replete.Abelian`.
-/

universe w u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.ProEt

variable {S : Scheme.{u}}

/-- Limits of shape `ℕᵒᵖ` of abelian pro-étale sheaves. Registered explicitly: typeclass
search for limit shapes in sheaf categories is prohibitively slow. -/
instance : HasLimitsOfShape ℕᵒᵖ (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  Sheaf.instHasLimitsOfShape

/-- Products indexed by a small type of abelian pro-étale sheaves, registered
explicitly. -/
instance (ι : Type w) [Small.{u + 1} ι] :
    HasLimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  hasLimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink ι)).symm

/-- Products indexed by a small type of abelian groups, registered explicitly. -/
instance (ι : Type w) [Small.{u + 1} ι] :
    HasLimitsOfShape (Discrete ι) Ab.{u + 1} :=
  hasLimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink ι)).symm

/-- Products of epimorphisms of abelian pro-étale sheaves are epimorphisms
(BS, Proposition 3.1.9; the topos of pro-étale sheaves satisfies AB4*). -/
theorem epi_piMap {ι : Type w} [Small.{u + 1} ι]
    (A B : ι → Sheaf (ProEt.topology S) Ab.{u + 1}) (φ : ∀ i, A i ⟶ B i)
    [∀ i, Epi (φ i)] : Epi (Limits.Pi.map φ) :=
  EnoughProjectives.epi_piMap A B φ

/-- Products of abelian pro-étale sheaves preserve epimorphisms. -/
instance preservesEpimorphisms_lim_discrete (ι : Type w) [Small.{u + 1} ι] :
    Functor.PreservesEpimorphisms
      (lim (J := Discrete ι) (C := Sheaf (ProEt.topology S) Ab.{u + 1})) :=
  EnoughProjectives.preservesEpimorphisms_lim_discrete ι

/-- Products of abelian pro-étale sheaves are exact (AB4*). -/
instance hasExactLimitsOfShape_discrete (ι : Type w) [Small.{u + 1} ι] :
    HasExactLimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  EnoughProjectives.hasExactLimitsOfShape_discrete ι

/-- The category of abelian pro-étale sheaves is replete: projections from sequential limits
of epimorphic transition maps are epimorphisms. -/
instance isReplete : IsReplete (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  EnoughProjectives.isReplete

/-- **Mittag-Leffler for pro-étale abelian sheaves** (BS, Proposition 3.1.10; blueprint
`prop:lim-exact-replete`): the limit of a levelwise short exact sequence of inverse
systems of abelian pro-étale sheaves is short exact whenever the first system has
epimorphic transition maps. -/
theorem shortExact_limMap {T : ShortComplex (ℕᵒᵖ ⥤ Sheaf (ProEt.topology S) Ab.{u + 1})}
    (hTk : ∀ k : ℕᵒᵖ, (T.map ((CategoryTheory.evaluation ℕᵒᵖ
      (Sheaf (ProEt.topology S) Ab.{u + 1})).obj k)).ShortExact)
    (hX₁ : ∀ n : ℕ, Epi (SequentialSystem.transition T.X₁ n)) :
    (T.map lim).ShortExact :=
  IsReplete.shortExact_limMap hTk hX₁

/-- **The Milnor sequence for pro-étale abelian sheaves** (BS, Proposition 3.1.10):
if `G` has epimorphic transition maps, the sequence `0 → lim G → ∏ Gₙ → ∏ Gₙ → 0`
is short exact. -/
theorem shortExact_telescope (G : ℕᵒᵖ ⥤ Sheaf (ProEt.topology S) Ab.{u + 1})
    (hG : ∀ n, Epi (SequentialSystem.transition G n)) :
    (ShortComplex.mk (SequentialSystem.limToPi G) (SequentialSystem.telescope G)
      (SequentialSystem.limToPi_comp_telescope G)).ShortExact :=
  IsReplete.shortExact_telescope G hG

end AlgebraicGeometry.Scheme.ProEt
