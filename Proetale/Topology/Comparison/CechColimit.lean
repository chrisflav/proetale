/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Pro.CechColimit
import Proetale.Topology.Comparison.Affine

/-!
# Čech cocycles of pullbacks of injective sheaves are coboundaries

For **any** morphism `q : W ⟶ U₀` of affine pro-étale objects and an injective abelian sheaf
`I` on the small étale site, every positive-degree Čech cocycle of `ν^*I` along `q` is a
coboundary. This is a direct instantiation of `CategoryTheory.ProSite.exists_coboundary`.
-/

universe u

open CategoryTheory Limits Opposite Abelian

namespace AlgebraicGeometry.Scheme.AffineProEt

variable {S : Scheme.{u}}

/-- Positive-degree Čech cocycles of the pullback of an injective abelian sheaf
along any morphism of affine pro-étale objects are coboundaries. -/
lemma exists_coboundary {W U₀ : S.AffineProEt} (q : W ⟶ U₀)
    (I : Sheaf S.smallEtaleTopology Ab.{u + 1}) (hI : Injective I) (m : ℕ)
    (φ : cechFree.{u + 1} (ProEt.topology S) ((AffineProEt.toProEt S).map q) (m + 1) ⟶
      (ProEt.sheafPullback S Ab.{u + 1}).obj I)
    (hφ : cechFreeD.{u + 1} (ProEt.topology S) ((AffineProEt.toProEt S).map q) (m + 1) ≫ φ = 0) :
    ∃ ψ : cechFree.{u + 1} (ProEt.topology S) ((AffineProEt.toProEt S).map q) m ⟶
        (ProEt.sheafPullback S Ab.{u + 1}).obj I,
      φ = cechFreeD.{u + 1} (ProEt.topology S) ((AffineProEt.toProEt S).map q) m ≫ ψ := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget Ab.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  exact ProSite.exists_coboundary.{u + 1, u} (AffineEtale.toAffineProEt S) (AffineEtale.Spec S)
    (AffineProEt.toProEt S) (toProEtale S) (AffineEtale.toAffineProEtCompToProEtIso S)
    (AffineProEt.topology S) S.smallEtaleTopology (ProEt.topology S)
    (fun G ↦ isSheaf_lan_toProEtale S G.obj G.property)
    (fun G ↦ ProEt.preservesRelativeFilteredColimits_lan_toProEtale S G.obj) q I hI m φ hφ

end AlgebraicGeometry.Scheme.AffineProEt
