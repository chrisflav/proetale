/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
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
projections `toZModPow n` are continuous: the topology of `ℤ_[ℓ]` is the inverse limit
topology. -/
lemma continuous_of_forall_continuous_toZModPow {U : Type*} [TopologicalSpace U]
    (f : U → ℤ_[ℓ]) (hf : ∀ n, Continuous fun x ↦ PadicInt.toZModPow n (f x)) :
    Continuous f := by
  -- Use the metric characterization: for `x₀` and `ε > 0` pick `n` with
  -- `(ℓ : ℝ)⁻¹ ^ n < ε`; on the open set
  -- `{x | toZModPow n (f x) = toZModPow n (f x₀)}` (open by `hf n`, discrete target)
  -- one has `f x - f x₀ ∈ ker (toZModPow n) = span {ℓ^n}`, hence
  -- `‖f x - f x₀‖ ≤ ℓ⁻ⁿ < ε` (`PadicInt.norm_le_pow_iff_mem_span_pow`,
  -- `PadicInt.ker_toZModPow`). Conclude with `Metric.continuous_iff`
  -- (mind `zpow` vs `pow` normalization for the radius).
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  have hopen : IsOpen {x : U | PadicInt.toZModPow n (f x) = PadicInt.toZModPow n (f x₀)} :=
    (isOpen_discrete {PadicInt.toZModPow n (f x₀)}).preimage (hf n)
  have hmem : {x : U | PadicInt.toZModPow n (f x) = PadicInt.toZModPow n (f x₀)} ∈
      nhds x₀ := hopen.mem_nhds rfl
  refine Filter.eventually_of_mem hmem fun x hx ↦ ?_
  have h1 : PadicInt.toZModPow (p := ℓ) n (f x - f x₀) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hx
  have h2 : ‖f x - f x₀‖ ≤ (ℓ : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow (p := ℓ) n,
      RingHom.mem_ker]
    exact h1
  calc dist (f x) (f x₀) = ‖f x - f x₀‖ := dist_eq_norm _ _
    _ ≤ (ℓ : ℝ) ^ (-(n : ℤ)) := h2
    _ < ε := hn

/-- A compatible family of continuous maps `U → ℤ/ℓⁿℤ` arises from a unique continuous
map `U → ℤ_[ℓ]`. -/
theorem existsUnique_continuousMap_padicInt {U : Type*} [TopologicalSpace U]
    (g : ∀ n, C(U, ZMod (ℓ ^ n)))
    (hg : ∀ n, (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) ∘
      (g (n + 1)) = g n) :
    ∃! f : C(U, ℤ_[ℓ]), ∀ n x, PadicInt.toZModPow n (f x) = g n x := by
  -- Existence: upgrade `hg` from successive indices to all pairs `m ≤ n` (induction);
  -- form the subring `R ≤ ∀ n, ZMod (ℓ ^ n)` of compatible families
  -- (`Subring` with carrier `{s | ∀ m n (h : m ≤ n), ZMod.castHom (pow_dvd_pow ℓ h) _
  -- (s n) = s m}`; closure under the ring operations is componentwise), with the
  -- projections `R →+* ZMod (ℓ ^ n)`; `PadicInt.lift` (with
  -- `PadicInt.lift_spec`) produces `R →+* ℤ_[ℓ]`. The map
  -- `f := fun x ↦ lift ⟨fun n ↦ g n x, _⟩` satisfies `toZModPow n ∘ f = g n`
  -- (`lift_spec` applied pointwise), and is continuous by
  -- `continuous_of_forall_continuous_toZModPow` since
  -- `toZModPow n ∘ f = g n` is continuous.
  -- Uniqueness: two such `f f'` agree pointwise since `toZModPow n (f x) = toZModPow n
  -- (f' x)` for all `n` implies `f x = f' x` (`PadicInt.ext_of_toZModPow` or
  -- `PadicInt.eq_of_forall_toZModPow_eq` — grep for the exact name; it follows from
  -- `PadicInt.dense_range_intCast`-style arguments or directly from
  -- `norm_le_pow_iff_mem_span_pow`: `‖f x - f' x‖ ≤ ℓ⁻ⁿ` for all `n` forces equality).
  -- Upgrade the compatibility from successive indices to all pairs `m ≤ n`.
  have hg' : ∀ (x : U) (m n : ℕ) (h : m ≤ n),
      ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (g n x) = g m x := by
    intro x m n h
    induction n, h using Nat.le_induction with
    | base =>
      rw [ZMod.castHom_apply, ZMod.cast_id]
    | succ n hmn ih =>
      have h1 : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (g (n + 1) x) =
          g n x := congrFun (hg n) x
      have h2 : ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m))
            (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (g (n + 1) x)) =
          ZMod.castHom (pow_dvd_pow ℓ (hmn.trans (Nat.le_succ n))) (ZMod (ℓ ^ m))
            (g (n + 1) x) :=
        RingHom.congr_fun
          (ZMod.castHom_comp (pow_dvd_pow ℓ hmn) (pow_dvd_pow ℓ (Nat.le_succ n)))
          (g (n + 1) x)
      calc ZMod.castHom (pow_dvd_pow ℓ (hmn.trans (Nat.le_succ n))) (ZMod (ℓ ^ m))
            (g (n + 1) x)
          = ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m))
              (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (g (n + 1) x)) :=
            h2.symm
        _ = ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m)) (g n x) := by rw [h1]
        _ = g m x := ih
  -- The subring of compatible families in the product of the `ℤ/ℓⁿℤ`.
  let R : Subring (∀ n, ZMod (ℓ ^ n)) :=
    { carrier := {s | ∀ (m n : ℕ) (h : m ≤ n),
        ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (s n) = s m}
      one_mem' := fun m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) 1 = 1
        rw [map_one]
      mul_mem' := fun {a b} ha hb m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (a n * b n) = a m * b m
        rw [map_mul, ha m n h, hb m n h]
      zero_mem' := fun m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) 0 = 0
        rw [map_zero]
      add_mem' := fun {a b} ha hb m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (a n + b n) = a m + b m
        rw [map_add, ha m n h, hb m n h]
      neg_mem' := fun {a} ha m n h ↦ by
        change ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (-(a n)) = -(a m)
        rw [map_neg, ha m n h] }
  -- The compatible projections out of `R`, in the shape required by `PadicInt.lift`.
  have compat : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow ℓ hk) (ZMod (ℓ ^ k1))).comp
        ((Pi.evalRingHom (fun k ↦ ZMod (ℓ ^ k)) k2).comp R.subtype) =
      (Pi.evalRingHom (fun k ↦ ZMod (ℓ ^ k)) k1).comp R.subtype := by
    intro k1 k2 hk
    refine RingHom.ext fun s ↦ ?_
    exact s.property k1 k2 hk
  have hmem : ∀ x : U, (fun n ↦ g n x) ∈ R := fun x m n h ↦ hg' x m n h
  -- The candidate map, via the universal property of `ℤ_[ℓ]`.
  have hφ : ∀ (n : ℕ) (x : U),
      PadicInt.toZModPow n (PadicInt.lift compat ⟨fun k ↦ g k x, hmem x⟩) = g n x :=
    fun n x ↦ RingHom.congr_fun (PadicInt.lift_spec compat n) ⟨fun k ↦ g k x, hmem x⟩
  have hcont : Continuous fun x ↦ PadicInt.lift compat ⟨fun k ↦ g k x, hmem x⟩ :=
    continuous_of_forall_continuous_toZModPow ℓ _ fun n ↦
      (g n).continuous.congr fun x ↦ (hφ n x).symm
  refine ⟨⟨fun x ↦ PadicInt.lift compat ⟨fun k ↦ g k x, hmem x⟩, hcont⟩, hφ, ?_⟩
  intro f' hf'
  ext1 x
  exact PadicInt.ext_of_toZModPow.mp fun n ↦ (hf' n x).trans (hφ n x).symm

end Padic

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The inverse system `n ↦ ULift ℤ/ℓⁿℤ` of abelian groups, with the reduction maps as
transition maps. -/
noncomputable abbrev zmodAbSystem : ℕᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  EllAdicEtaleComparison.zmodAbSystem ℓ

set_option linter.unusedSectionVars false in
lemma zmodAbSystem_obj (n : ℕ) :
    (zmodAbSystem ℓ).obj (op n) = AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ n))) :=
  rfl

set_option linter.unusedSectionVars false in
/-- The transition maps of `zmodAbSystem` are the (`ULift`ed) reduction maps. -/
lemma zmodAbSystem_transition (n : ℕ) :
    SequentialSystem.transition (zmodAbSystem ℓ) n =
      AddCommGrpCat.uliftFunctor.{u + 1}.map (AddCommGrpCat.ofHom
        (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))).toAddMonoidHom) :=
  EllAdicEtaleComparison.zmodAbSystem_map_succ ℓ n

lemma epi_transition_zmodAbSystem (n : ℕ) :
    Epi (SequentialSystem.transition (zmodAbSystem ℓ) n) := by
  -- By `zmodAbSystem_transition` and `AddCommGrpCat.epi_iff_surjective`: the reduction
  -- `ZMod.castHom : ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` is surjective (`ZMod.castHom_surjective` or via
  -- `ZMod.natCast_self_eq_zero`/`ZMod.natCast_rightInverse`-style arguments; grep for
  -- the right lemma — `ZMod.castHom_surjective` exists for `m ∣ n`), and `ULift`
  -- preserves surjectivity.
  rw [zmodAbSystem_transition ℓ n, AddCommGrpCat.epi_iff_surjective]
  intro y
  obtain ⟨y⟩ := y
  obtain ⟨z, hz⟩ := ZMod.castHom_surjective (pow_dvd_pow ℓ (Nat.le_succ n)) y
  exact ⟨ULift.up z, congrArg ULift.up hz⟩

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
  apply isLimitOfReflects (sheafToPresheaf (ProEt.topology X) Ab.{u + 1})
  refine evaluationJointlyReflectsLimits _ fun U ↦ ?_
  apply isLimitOfReflects (CategoryTheory.forget Ab.{u + 1})
  refine ((Types.isLimit_iff _).mpr ?_).some
  intro s hs
  let g : ∀ n : ℕ, C((unop U).left, ZMod (ℓ ^ n)) := fun n ↦ (s (op n)).down
  have hgfun : ∀ n : ℕ, (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) ∘
      g (n + 1) = g n := fun n ↦ by
    have htr := hs ((homOfLE (Nat.le_succ n)).op)
    dsimp only [Functor.comp_map] at htr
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

/-- The transition maps of the pulled-back system are epimorphisms. -/
lemma epi_transition_zmodSystem_sheafPullback (n : ℕ) :
    Epi (SequentialSystem.transition
      (zmodSystem X ℓ ⋙ ProEt.sheafPullback X Ab.{u + 1}) n) := by
  have : (ProEt.sheafPullback X Ab.{u + 1}).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (ProEt.sheafAdjunction X Ab.{u + 1})
  exact SequentialSystem.epi_transition_whisker _ (epi_transition_zmodSystem X ℓ) n

end ProEt

end AlgebraicGeometry.Scheme
