/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.NumberTheory.Padics.PadicIntegers
import Proetale.Topology.Comparison.ProetConstantSheaf
import Proetale.Topology.Comparison.RepleteExact

/-!
# The `ℓ`-adic sheaf as a limit of `ℤ/ℓⁿ`-sheaves

We identify the (`ULift`ed) `ℓ`-adic sheaf `X.ellAdicSheaf ℓ` on the pro-étale site of a
scheme `X` with the inverse limit of the pullbacks of the constant étale sheaves
`ℤ/ℓⁿℤ`:

- `AlgebraicGeometry.Scheme.ProEt.zmodSystem`: the inverse system
  `n ↦ (constant étale sheaf at ℤ/ℓⁿℤ)` with the reduction maps as transitions; its
  transition maps are epimorphisms.
- `AlgebraicGeometry.Scheme.ProEt.ellAdicSheafLimitIso`:
  `ULift (ellAdicSheaf) ≅ lim_n ν^*(ℤ/ℓⁿℤ)`.

Sectionwise this is the topological statement that `ℤ_[ℓ]` is the inverse limit of the
finite discrete groups `ℤ/ℓⁿℤ`: a continuous map `U → ℤ_[ℓ]` is the same as a compatible
family of continuous maps `U → ℤ/ℓⁿℤ` (`PadicInt.lift` and the fact that the topology of
`ℤ_[ℓ]` is detected by the quotients `toZModPow`).
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

namespace ProEt

section Padic

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The projections `ℤ_[ℓ] → ℤ/ℓⁿℤ` are continuous. -/
lemma continuous_toZModPow (n : ℕ) : Continuous (PadicInt.toZModPow (p := ℓ) n) :=
  EllAdicEtaleComparison.continuous_toZModPow ℓ n

/-- A map into `ℤ_[ℓ]` is continuous as soon as its compositions with all the
projections `toZModPow n` are continuous. -/
lemma continuous_of_forall_continuous_toZModPow {U : Type*} [TopologicalSpace U]
    (f : U → ℤ_[ℓ]) (hf : ∀ n, Continuous fun x ↦ PadicInt.toZModPow n (f x)) :
    Continuous f :=
  PadicInt.continuous_of_forall_continuous_toZModPow ℓ f hf

/-- A compatible family of continuous maps `U → ℤ/ℓⁿℤ` arises from a unique continuous
map `U → ℤ_[ℓ]`. -/
theorem existsUnique_continuousMap_padicInt {U : Type*} [TopologicalSpace U]
    (g : ∀ n, C(U, ZMod (ℓ ^ n)))
    (hg : ∀ n, (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) ∘
      (g (n + 1)) = g n) :
    ∃! f : C(U, ℤ_[ℓ]), ∀ n x, PadicInt.toZModPow n (f x) = g n x :=
  PadicInt.existsUnique_continuousMap_padicInt ℓ g hg

end Padic

section ZModSystem

variable (ℓ : ℕ)

/-- The inverse system `n ↦ ULift ℤ/ℓⁿℤ` of abelian groups, with the reduction maps as
transition maps. -/
noncomputable abbrev zmodAbSystem : ℕᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  EllAdicEtaleComparison.zmodAbSystem ℓ

lemma zmodAbSystem_obj (n : ℕ) :
    (zmodAbSystem ℓ).obj (op n) = AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ n))) :=
  rfl

/-- The transition maps of `zmodAbSystem` are the (`ULift`ed) reduction maps. -/
lemma zmodAbSystem_transition (n : ℕ) :
    SequentialSystem.transition (zmodAbSystem ℓ) n =
      AddCommGrpCat.uliftFunctor.{u + 1}.map (AddCommGrpCat.ofHom
        (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))).toAddMonoidHom) :=
  EllAdicEtaleComparison.zmodAbSystem_map_succ ℓ n

lemma epi_transition_zmodAbSystem (n : ℕ) :
    Epi (SequentialSystem.transition (zmodAbSystem ℓ) n) := by
  rw [zmodAbSystem_transition ℓ n, AddCommGrpCat.epi_iff_surjective]
  intro y
  obtain ⟨y⟩ := y
  obtain ⟨z, hz⟩ := ZMod.castHom_surjective (pow_dvd_pow ℓ (Nat.le_succ n)) y
  exact ⟨ULift.up z, congrArg ULift.up hz⟩

end ZModSystem

variable (X : Scheme.{u}) (ℓ : ℕ)

/-- The inverse system of constant étale sheaves `ℤ/ℓⁿℤ` on the small étale site. -/
noncomputable def zmodSystem : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology Ab.{u + 1} :=
  zmodAbSystem ℓ ⋙ constantSheaf X.smallEtaleTopology Ab.{u + 1}

lemma epi_transition_zmodSystem (n : ℕ) :
    Epi (SequentialSystem.transition (zmodSystem X ℓ) n) :=
  -- The constant sheaf functor is a left adjoint (`constantSheafAdj`), hence preserves
  -- epimorphisms.
  haveI : (constantSheaf X.smallEtaleTopology Ab.{u + 1}).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      (constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X))
  SequentialSystem.epi_transition_whisker (constantSheaf X.smallEtaleTopology Ab.{u + 1})
    (epi_transition_zmodAbSystem ℓ) n

variable [Fact ℓ.Prime]

section LimitCone

/-- The canonical comparison from the pulled-back constant `ℤ/ℓⁿℤ` system to the continuous
`ℤ/ℓⁿℤ` system is a natural isomorphism. -/
private noncomputable def pullbackConstantToTopologicalSystemIso :
    zmodSystem X ℓ ⋙ ProEt.sheafPullback X Ab.{u + 1} ≅
      EllAdicEtaleComparison.zmodContinuousSystem X ℓ := by
  have : ∀ k : ℕᵒᵖ,
      IsIso ((EllAdicEtaleComparison.pullbackConstantToTopologicalSystemHom X ℓ).app k) :=
    fun ⟨n⟩ ↦ inferInstanceAs (IsIso
      (EllAdicEtaleComparison.pullbackConstantToTopological X (ZMod (ℓ ^ n))))
  have : IsIso (EllAdicEtaleComparison.pullbackConstantToTopologicalSystemHom X ℓ) :=
    NatIso.isIso_of_isIso_app _
  exact asIso (EllAdicEtaleComparison.pullbackConstantToTopologicalSystemHom X ℓ)

/-- `EllAdicEtaleComparison.ellAdicCone X ℓ` is a limit cone for `zmodContinuousSystem X ℓ`:
sectionwise, a continuous map to `ℤ_[ℓ]` is equivalent to a compatible family of continuous maps
to `ℤ/ℓⁿℤ`. -/
private noncomputable def isLimitEllAdicContinuousCone :
    IsLimit (EllAdicEtaleComparison.ellAdicCone X ℓ) := by
  refine Site.isLimitSheaf_of_sections_existsUnique (EllAdicEtaleComparison.ellAdicCone X ℓ)
    fun U s hs ↦ ?_
  let g : ∀ n : ℕ, C(U.left, ZMod (ℓ ^ n)) := fun n ↦ (s (op n)).down
  have hgfun : ∀ n : ℕ, (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) ∘
      g (n + 1) = g n := fun n ↦ by
    have htr := hs ((homOfLE (Nat.le_succ n)).op)
    have hmap : (EllAdicEtaleComparison.zmodContinuousSystem X ℓ).map (homOfLE (Nat.le_succ n)).op =
        topologicalSheafLiftedMap X (ZMod (ℓ ^ (n + 1)))
          (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))).toAddMonoidHom
          continuous_of_discreteTopology :=
      EllAdicEtaleComparison.zmodContinuousSystem_map_succ X ℓ n
    rw [hmap] at htr
    funext x
    exact ContinuousMap.congr_fun (congrArg ULift.down htr) x
  obtain ⟨f, hf, huniq⟩ := existsUnique_continuousMap_padicInt ℓ g hgfun
  refine ⟨ULift.up f, fun ⟨n⟩ ↦ ?_, fun y hy ↦ ?_⟩
  · exact congrArg ULift.up.{u + 1} (ContinuousMap.ext fun x ↦ hf n x)
  · exact ULift.ext (huniq y.down fun n x ↦
      ContinuousMap.congr_fun (congrArg ULift.down (hy (op n))) x)

end LimitCone

/-- **The `ℓ`-adic sheaf is the limit of the `ℤ/ℓⁿℤ`-sheaves**: the `ULift`ed
`X.ellAdicSheaf ℓ` is the inverse limit over `n` of the pullbacks to the pro-étale site
of the constant étale sheaves `ℤ/ℓⁿℤ`. -/
noncomputable def ellAdicSheafLimitIso :
    (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ) ≅
      limit (zmodSystem X ℓ ⋙ ProEt.sheafPullback X Ab.{u + 1}) :=
  (isLimitEllAdicContinuousCone X ℓ).conePointUniqueUpToIso (limit.isLimit _) ≪≫
    (HasLimit.isoOfNatIso (pullbackConstantToTopologicalSystemIso X ℓ)).symm

/-- The legs of `ellAdicSheafLimitIso`: composing with the limit projections recovers
the reduction maps `ℤ_[ℓ] → ℤ/ℓⁿℤ` on the sheaves of continuous functions, up to the
comparison isomorphism with the pullback of the constant sheaf. -/
lemma ellAdicSheafLimitIso_hom_π (n : ℕ) :
    (ellAdicSheafLimitIso X ℓ).hom ≫
        limit.π (zmodSystem X ℓ ⋙ ProEt.sheafPullback X Ab.{u + 1}) (op n) =
      topologicalSheafLiftedMap X ℤ_[ℓ] (PadicInt.toZModPow n).toAddMonoidHom
          (continuous_toZModPow ℓ n) ≫
        (sheafPullbackConstantTopologicalIso X (ZMod (ℓ ^ n))).inv := by
  dsimp [ellAdicSheafLimitIso]
  rw [Category.assoc, HasLimit.isoOfNatIso_inv_π, ← Category.assoc]
  have h1 : ((isLimitEllAdicContinuousCone X ℓ).conePointUniqueUpToIso (limit.isLimit _)).hom ≫
      limit.π (EllAdicEtaleComparison.zmodContinuousSystem X ℓ) (op n) =
      (EllAdicEtaleComparison.ellAdicCone X ℓ).π.app (op n) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (isLimitEllAdicContinuousCone X ℓ)
      (limit.isLimit _) (op n)
  rw [h1]
  congr 1
  have hhom : (pullbackConstantToTopologicalSystemIso X ℓ).hom.app (op n) =
      (sheafPullbackConstantTopologicalIso X (ZMod (ℓ ^ n))).hom :=
    pullbackConstantToTopological_eq X (ZMod (ℓ ^ n))
  rw [← cancel_epi (sheafPullbackConstantTopologicalIso X (ZMod (ℓ ^ n))).hom,
    Iso.hom_inv_id, ← hhom]
  exact congrArg (fun nt ↦ nt.app (op n)) (pullbackConstantToTopologicalSystemIso X ℓ).hom_inv_id

end ProEt

end AlgebraicGeometry.Scheme
