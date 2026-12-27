/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Topology.Comparison.ContinuousComparison

/-!
# The canonical map from pro-étale cohomology of a limit to the limit of cohomologies

For an inverse system `F` of abelian sheaves on the small étale site of `S` with
epimorphic transition maps, the canonical comparison map
`Ext.extLimitToLimit : H^{i+1}(S_proét, lim ν^*Fₙ) ⟶ lim_n H^{i+1}(S_proét, ν^*Fₙ)`
is bijective whenever the degree-`i` level system satisfies the Mittag-Leffler condition.

This file instantiates the general homological comparison
`CategoryTheory.Abelian.Ext.bijective_extLimitToLimit_of_isMittagLeffler`
(`Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.RepleteLimit`) for the pullback
functor `ProEt.sheafPullback S Ab.{u + 1}`.
-/

universe u

open CategoryTheory Limits Opposite Abelian

namespace AlgebraicGeometry.Scheme.ProEt

variable {S : Scheme.{u}}

/-- **`Ext` into the limit of a pulled-back system is the limit of the levelwise
`Ext`-groups, under a Mittag-Leffler hypothesis** (the `lim¹`-free case of Jannsen's
exact sequence, in its canonical-map form): for an inverse system `F` of abelian
sheaves on the small étale site of `S` with epimorphic transition maps, the canonical
map from the pro-étale cohomology of `lim ν^*Fₙ` in degree `i + 1` to the inverse limit
of the pro-étale cohomology groups of the `ν^*Fₙ` is bijective, provided the degree-`i`
level system satisfies the Mittag-Leffler condition. -/
theorem bijective_extLimitToLimit_of_isMittagLeffler
    (F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1})
    (hF : ∀ n, Epi (SequentialSystem.transition F n)) (i : ℕ)
    (hML : (((F ⋙ ProEt.sheafPullback S Ab.{u + 1}) ⋙
      extFunctorObj (proetaleConstantUnit S) i) ⋙
        CategoryTheory.forget AddCommGrpCat.{u + 1}).IsMittagLeffler) :
    Function.Bijective (ConcreteCategory.hom (Ext.extLimitToLimit
      (proetaleConstantUnit S) (F ⋙ ProEt.sheafPullback S Ab.{u + 1}) (i + 1))) :=
  Ext.bijective_extLimitToLimit_of_isMittagLeffler (ProEt.sheafPullback S Ab.{u + 1})
    (proetaleConstantUnit S) (fun K _ q hq ↦ subsingleton_H_sheafPullback_injective K q hq)
    F hF i hML

end AlgebraicGeometry.Scheme.ProEt
