/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Definitions
import Proetale.Replete.ExtLimit
import Proetale.Topology.Comparison.CohomologyComparison
import Proetale.Topology.Comparison.ProetConstantSheaf
import Proetale.Topology.Comparison.RepleteExact

/-!
# Comparison of continuous étale and pro-étale cohomology

Let `S` be a scheme and `F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab` an inverse system of
abelian sheaves on the small étale site of `S` with epimorphic transition maps. We
compare the *continuous étale cohomology* of `(Fₙ)ₙ` in the sense of Jannsen with the
pro-étale cohomology of `lim ν^* Fₙ` (BS, Proposition 5.6.2; blueprint
`thm:comparison-continuous`).

This file instantiates `CategoryTheory.Abelian.Ext.nonempty_const_addEquiv_limit_of_fullyFaithful`
(`Proetale.Replete.ExtLimit`) for the fully faithful exact pullback functor
`ProEt.sheafPullback S Ab.{u + 1}`.
-/

universe u

open CategoryTheory Limits Opposite Abelian

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

namespace ProEt

/-! ### Instances for the category of inverse systems -/

instance : HasProductsOfShape ℕ (Sheaf S.smallEtaleTopology Ab.{u + 1}) :=
  Sheaf.instHasLimitsOfShape

instance : EnoughInjectives (Sheaf S.smallEtaleTopology Ab.{u + 1}) :=
  IsGrothendieckAbelian.enoughInjectives.{u + 1}

instance : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}) :=
  inferInstance

instance : HasExt.{u + 1} (ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}) :=
  hasExt_of_enoughInjectives _

instance : EnoughInjectives (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  inferInstance

end ProEt

/-- The constant abelian sheaf `ℤ` on the small étale site (the unit for sheaf
cohomology, see `CategoryTheory.Sheaf.H`). -/
noncomputable abbrev etaleConstantUnit : Sheaf S.smallEtaleTopology Ab.{u + 1} :=
  EllAdicEtaleComparison.etaleConstantInt S

/-- The constant abelian sheaf `ℤ` on the pro-étale site. -/
noncomputable abbrev proetaleConstantUnit : Sheaf (ProEt.topology S) Ab.{u + 1} :=
  EllAdicEtaleComparison.proetaleConstantInt S

/-- **Continuous étale cohomology** (Jannsen; blueprint
`def:continuous-etale-cohomology`): for an inverse system `F` of abelian sheaves on the
small étale site of `S`, this is the `Ext`-group from the constant system on the constant
sheaf `ℤ` to `F` in the category of inverse systems. -/
noncomputable abbrev continuousH (F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1})
    (n : ℕ) : Type (u + 1) :=
  Ext ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F n

namespace ProEt

variable {S}

/-- The pullback of an injective abelian sheaf along `ν` has vanishing positive
cohomology, by the levelwise comparison `ProEt.mapExt_bijective_sheafPullback`. -/
lemma subsingleton_H_sheafPullback_injective
    (K : Sheaf S.smallEtaleTopology Ab.{u + 1}) [Injective K] :
    ∀ q, 0 < q → Subsingleton (Sheaf.H ((ProEt.sheafPullback S Ab.{u + 1}).obj K) q) := by
  intro q hq
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq).symm⟩
  have h1 : Subsingleton (Ext (etaleConstantUnit S) K (m + 1)) :=
    Ext.subsingleton_of_injective _ _ m
  have h2 : Subsingleton (Ext ((ProEt.sheafPullback S Ab.{u + 1}).obj (etaleConstantUnit S))
      ((ProEt.sheafPullback S Ab.{u + 1}).obj K) (m + 1)) :=
    (AddEquiv.ofBijective ((ProEt.sheafPullback S Ab.{u + 1}).mapExtAddHom
      (etaleConstantUnit S) K (m + 1))
      (mapExt_bijective_sheafPullback (etaleConstantUnit S) K (m + 1))).symm.toEquiv.subsingleton
  exact Abelian.Ext.subsingleton_of_iso
    (sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ))) (m + 1) h2

/-- The natural identification `Hom(Δℤ_ét, F) ≃+ Hom(ℤ_proét, lim ν^* Fₙ)`. -/
noncomputable def homEquivZero (F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}) :
    ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S) ⟶ F) ≃+
      (proetaleConstantUnit S ⟶ limit (F ⋙ ProEt.sheafPullback S Ab.{u + 1})) :=
  Ext.homEquivLimOfFullyFaithful (ProEt.sheafPullback S Ab.{u + 1})
    (ProEt.sheafAdjunction S Ab.{u + 1}).fullyFaithfulLOfIsIsoUnit
    (sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ))) F

/-- Naturality of `homEquivZero`. -/
lemma homEquivZero_naturality {F G : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}}
    (τ : F ⟶ G) (φ : (Functor.const ℕᵒᵖ).obj (etaleConstantUnit S) ⟶ F) :
    homEquivZero G (φ ≫ τ) = homEquivZero F φ ≫
      limMap (Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) :=
  Ext.homEquivLimOfFullyFaithful_naturality (ProEt.sheafPullback S Ab.{u + 1})
    (ProEt.sheafAdjunction S Ab.{u + 1}).fullyFaithfulLOfIsIsoUnit
    (sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ))) τ φ

/-- **Comparison of continuous étale and pro-étale cohomology** (BS, Proposition 5.6.2;
blueprint `thm:comparison-continuous`): for an inverse system `(Fₙ)ₙ` of abelian sheaves
on the small étale site of `S` with epimorphic transition maps, continuous étale
cohomology agrees with the pro-étale cohomology of `lim ν^* Fₙ`:
`H^i_cont(X, (Fₙ)) ≅ H^i(X_proét, lim ν^* Fₙ)`. -/
theorem nonempty_continuousH_addEquiv_H_limit
    (F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1})
    (hF : ∀ n, Epi (SequentialSystem.transition F n)) (i : ℕ) :
    Nonempty (continuousH S F i ≃+
      Sheaf.H (limit (F ⋙ ProEt.sheafPullback S Ab.{u + 1})) i) :=
  Ext.nonempty_const_addEquiv_limit_of_fullyFaithful (ProEt.sheafPullback S Ab.{u + 1})
    (ProEt.sheafAdjunction S Ab.{u + 1}).fullyFaithfulLOfIsIsoUnit
    (sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
    (fun K q ↦ mapExt_bijective_sheafPullback (etaleConstantUnit S) K (q + 1)) F hF i

end ProEt

end AlgebraicGeometry.Scheme
