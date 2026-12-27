/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Definitions
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.RepleteLimit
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

This file instantiates the general homological comparison
`CategoryTheory.Abelian.Ext.nonempty_const_addEquiv_limit`
(`Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.RepleteLimit`) for the exact
pullback functor `ProEt.sheafPullback S Ab.{u + 1}` into the replete AB4* abelian
category `Sheaf (ProEt.topology S) Ab.{u + 1}`.
-/

universe v₁ u₁ u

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

/-- In degree zero, continuous cohomology is the sections of the limit sheaf:
`Hom(Δℤ, F) ≅ Hom(ℤ, lim F) = H⁰(X_ét, lim Fₙ)`. -/
noncomputable def continuousHZeroAddEquiv (F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology
    Ab.{u + 1}) : continuousH S F 0 ≃+ Sheaf.H (limit F) 0 :=
  Ext.addEquiv₀.trans ((constLimAdj.homAddEquiv (etaleConstantUnit S) F).trans
    Ext.addEquiv₀.symm)

/-- The pullback of an injective abelian sheaf along `ν` has vanishing positive
cohomology, by the levelwise comparison `ProEt.mapExt_bijective_sheafPullback`. -/
lemma subsingleton_H_sheafPullback_injective
    (K : Sheaf S.smallEtaleTopology Ab.{u + 1}) [Injective K] :
    ∀ q, 0 < q → Subsingleton (Sheaf.H ((ProEt.sheafPullback S Ab.{u + 1}).obj K) q) := by
  intro q hq
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq).symm⟩
  have h2 : Subsingleton (Ext ((ProEt.sheafPullback S Ab.{u + 1}).obj (etaleConstantUnit S))
      ((ProEt.sheafPullback S Ab.{u + 1}).obj K) (m + 1)) :=
    haveI h1 : Subsingleton (Ext (etaleConstantUnit S) K (m + 1)) :=
      Ext.subsingleton_of_injective _ _ m
    (AddEquiv.ofBijective ((ProEt.sheafPullback S Ab.{u + 1}).mapExtAddHom
      (etaleConstantUnit S) K (m + 1))
      (mapExt_bijective_sheafPullback (etaleConstantUnit S) K (m + 1))).symm.toEquiv.subsingleton
  exact Abelian.Ext.subsingleton_of_iso
    (sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ))) (m + 1) h2

/-- The limit of an inverse system of acyclic abelian pro-étale sheaves with split
epimorphic transition maps is acyclic. -/
lemma subsingleton_H_limit_of_isSplitEpi
    (G : ℕᵒᵖ ⥤ Sheaf (ProEt.topology S) Ab.{u + 1})
    (hsplit : ∀ n, IsSplitEpi (SequentialSystem.transition G n))
    (hacyc : ∀ (k : ℕᵒᵖ) (q : ℕ), 0 < q → Subsingleton (Sheaf.H (G.obj k) q)) :
    ∀ q, 0 < q → Subsingleton (Sheaf.H (limit G) q) :=
  Ext.subsingleton_limit_of_isSplitEpi (proetaleConstantUnit S) G hsplit hacyc

/-! ### The degree-zero comparison equivalence -/

private def precompAddEquivOfIso {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {X X' W : C} (e : X ≅ X') : (X ⟶ W) ≃+ (X' ⟶ W) where
  toFun f := e.inv ≫ f
  invFun g := e.hom ≫ g
  left_inv f := Iso.hom_inv_id_assoc e f
  right_inv g := Iso.inv_hom_id_assoc e g
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

private lemma precompAddEquivOfIso_comp {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {X X' W W' : C} (e : X ≅ X') (f : X ⟶ W) (w : W ⟶ W') :
    precompAddEquivOfIso e (f ≫ w) = precompAddEquivOfIso e f ≫ w :=
  (Category.assoc _ _ _).symm

private noncomputable def whiskerAddEquiv
    (F G : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}) :
    (F ⟶ G) ≃+ (F ⋙ ProEt.sheafPullback S Ab.{u + 1} ⟶
      G ⋙ ProEt.sheafPullback S Ab.{u + 1}) :=
  AddEquiv.mk'
    ((((ProEt.sheafAdjunction S Ab.{u + 1}).fullyFaithfulLOfIsIsoUnit).whiskeringRight
      ℕᵒᵖ).homEquiv)
    fun _ _ ↦ ((Functor.whiskeringRight ℕᵒᵖ (Sheaf S.smallEtaleTopology Ab.{u + 1})
      (Sheaf (ProEt.topology S) Ab.{u + 1})).obj (ProEt.sheafPullback S Ab.{u + 1})).map_add

private noncomputable def constUnitIso :
    (Functor.const ℕᵒᵖ).obj (etaleConstantUnit S) ⋙ ProEt.sheafPullback S Ab.{u + 1} ≅
      (Functor.const ℕᵒᵖ).obj (proetaleConstantUnit S) :=
  Functor.constComp ℕᵒᵖ (etaleConstantUnit S) (ProEt.sheafPullback S Ab.{u + 1}) ≪≫
    (Functor.const ℕᵒᵖ).mapIso
      (sheafPullbackConstantIso S (AddCommGrpCat.of (ULift.{u + 1} ℤ)))

/-- The natural identification `Hom(Δℤ_ét, F) ≃+ Hom(ℤ_proét, lim ν^* Fₙ)`. -/
noncomputable def homEquivZero (F : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}) :
    ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S) ⟶ F) ≃+
      (proetaleConstantUnit S ⟶ limit (F ⋙ ProEt.sheafPullback S Ab.{u + 1})) :=
  (whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F).trans
    ((precompAddEquivOfIso (constUnitIso (S := S))).trans
      (constLimAdj.homAddEquiv (proetaleConstantUnit S)
        (F ⋙ ProEt.sheafPullback S Ab.{u + 1})))

/-- Naturality of `homEquivZero`. -/
lemma homEquivZero_naturality {F G : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology Ab.{u + 1}}
    (τ : F ⟶ G) (φ : (Functor.const ℕᵒᵖ).obj (etaleConstantUnit S) ⟶ F) :
    homEquivZero G (φ ≫ τ) = homEquivZero F φ ≫
      limMap (Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) := by
  have h1 : whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) G (φ ≫ τ) =
      whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F φ ≫
        Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1}) :=
    ((Functor.whiskeringRight ℕᵒᵖ (Sheaf S.smallEtaleTopology Ab.{u + 1})
      (Sheaf (ProEt.topology S) Ab.{u + 1})).obj
        (ProEt.sheafPullback S Ab.{u + 1})).map_comp φ τ
  calc homEquivZero G (φ ≫ τ)
      = constLimAdj.homAddEquiv (proetaleConstantUnit S)
          (G ⋙ ProEt.sheafPullback S Ab.{u + 1})
          (precompAddEquivOfIso (constUnitIso (S := S))
            (whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) G
              (φ ≫ τ))) := rfl
    _ = constLimAdj.homAddEquiv (proetaleConstantUnit S)
          (G ⋙ ProEt.sheafPullback S Ab.{u + 1})
          (precompAddEquivOfIso (constUnitIso (S := S))
            (whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F φ) ≫
              Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) := by
        rw [h1, precompAddEquivOfIso_comp]
    _ = constLimAdj.homAddEquiv (proetaleConstantUnit S)
          (F ⋙ ProEt.sheafPullback S Ab.{u + 1})
          (precompAddEquivOfIso (constUnitIso (S := S))
            (whiskerAddEquiv ((Functor.const ℕᵒᵖ).obj (etaleConstantUnit S)) F φ)) ≫
          lim.map (Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) :=
        constLimAdj.homEquiv_naturality_right _ _
    _ = homEquivZero F φ ≫
          limMap (Functor.whiskerRight τ (ProEt.sheafPullback S Ab.{u + 1})) := rfl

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
  Ext.nonempty_const_addEquiv_limit (ProEt.sheafPullback S Ab.{u + 1})
    (etaleConstantUnit S) (proetaleConstantUnit S)
    homEquivZero (fun τ φ ↦ homEquivZero_naturality τ φ)
    (fun K _ q hq ↦ subsingleton_H_sheafPullback_injective K q hq) F hF i

end ProEt

end AlgebraicGeometry.Scheme
