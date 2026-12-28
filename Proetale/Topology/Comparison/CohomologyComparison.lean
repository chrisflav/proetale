/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Topology.Comparison.Acyclicity
import Proetale.Topology.Comparison.FreeSheaf

/-!
# Comparison of étale and pro-étale cohomology

Let `S` be a scheme and `ν^* : Sheaf S.smallEtaleTopology Ab ⥤ Sheaf (ProEt.topology S) Ab`
the pullback functor along the inclusion of the small étale site into the pro-étale site.
We instantiate `CategoryTheory.Site.mapExt_bijective_sheafPullback` to obtain:

- `AlgebraicGeometry.Scheme.ProEt.mapExt_bijective_sheafPullback`: `ν^*` induces bijections
  on all `Ext`-groups of abelian sheaves ([BS15, Corollary 5.1.8] in the abelian setting).
- `AlgebraicGeometry.Scheme.ProEt.sheafHAddEquiv`: for an abelian sheaf `K` on the small
  étale site, `H^n(S_proét, ν^*K) ≃+ H^n(S_ét, K)` ([BS15, Corollary 5.1.6]).
-/

universe u

open CategoryTheory Limits Opposite Abelian

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

instance (ι : Type (u + 1)) :
    HasColimitsOfShape (Discrete ι) (Sheaf S.smallEtaleTopology Ab.{u + 1}) :=
  Sheaf.instHasColimitsOfShape

instance (ι : Type (u + 1)) :
    HasColimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  Sheaf.instHasColimitsOfShape

namespace ProEt

variable {S}

/-- **Comparison of étale and pro-étale `Ext`-groups** ([BS15, Corollary 5.1.8]): the
pullback functor from abelian sheaves on the small étale site of `S` to abelian sheaves
on the pro-étale site of `S` induces bijections on all `Ext`-groups. -/
theorem mapExt_bijective_sheafPullback (F K : Sheaf S.smallEtaleTopology Ab.{u + 1}) (n : ℕ) :
    Function.Bijective ((ProEt.sheafPullback S Ab.{u + 1}).mapExtAddHom F K n) := by
  have : PreservesColimitsOfSize.{u + 1, u + 1} (ProEt.sheafPullback S Ab.{u + 1}) :=
    (ProEt.sheafAdjunction S Ab.{u + 1}).leftAdjoint_preservesColimits
  refine Site.mapExt_bijective_sheafPullback.{u + 1, u + 1} (AffineEtale.Spec S) (toProEtale S)
    S.smallEtaleTopology (ProEt.topology S) (fun V I hI k ↦ ?_) F K n
  exact Abelian.Ext.subsingleton_of_iso
    ((freeAbelianSheafFunctor.{u + 1} (ProEt.topology S)).mapIso
        ((AffineEtale.toAffineProEtCompToProEtIso S).app V) ≪≫
      (ProEt.sheafPullbackFreeIso S ((AffineEtale.Spec S).obj V)).symm) _
    (ProEt.subsingleton_ext_sheafPullback_injective S I hI
      ((AffineEtale.toAffineProEt S).obj V) k)

/-- **Comparison of étale and pro-étale cohomology** ([BS15, Corollary 5.1.6] in the
abelian setting): for an abelian sheaf `K` on the small étale site of `S`, the cohomology
of its pullback to the pro-étale site agrees with its cohomology. -/
noncomputable def sheafHAddEquiv (K : Sheaf S.smallEtaleTopology Ab.{u + 1}) (n : ℕ) :
    Sheaf.H ((ProEt.sheafPullback S Ab.{u + 1}).obj K) n ≃+ Sheaf.H K n :=
  (Abelian.Ext.precompAddEquiv
      (ProEt.sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
      ((ProEt.sheafPullback S Ab.{u + 1}).obj K) n).trans
    (AddEquiv.ofBijective _ (mapExt_bijective_sheafPullback
      ((constantSheaf S.smallEtaleTopology Ab.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))) K n)).symm

end ProEt

end AlgebraicGeometry.Scheme
