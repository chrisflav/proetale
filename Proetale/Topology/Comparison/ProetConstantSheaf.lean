/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Proetale.Topology.Comparison.Acyclicity
import Proetale.Topology.Comparison.FreeSheaf
import Proetale.Topology.TopologicalSheaf

/-!
# Sheaves of continuous maps on the pro-étale site and constant sheaves

For a topological abelian group `M`, the presheaf `U ↦ C(U, M)` is a sheaf for the fpqc
topology (`AlgebraicGeometry.continuousMapPresheafAb`), hence restricts to a sheaf on the
pro-étale site of a scheme `X`; for `M = ℤ_[ℓ]` this is `X.ellAdicSheaf ℓ`. We define
this restriction in general (`AlgebraicGeometry.Scheme.ProEt.topologicalSheaf`) together
with its `ULift` to `Ab.{u + 1}` (`ProEt.topologicalSheafLifted`), and instantiate
`CategoryTheory.Site.isIso_constantToContinuousMapSheaf` to obtain the key comparison
(BS, Lemma 4.2.12): for a *discrete* abelian group `M`, the canonical map from the constant
sheaf is an isomorphism:

- `AlgebraicGeometry.Scheme.ProEt.constantToTopologicalSheafLifted`
- `AlgebraicGeometry.Scheme.ProEt.isIso_constantToTopologicalSheafLifted`
- `AlgebraicGeometry.Scheme.ProEt.sheafPullbackConstantTopologicalIso` (combination with
  the pullback of the constant sheaf from the étale site).
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

namespace ProEt

section Topological

variable (M : Type) [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]

/-- The sheaf `U ↦ C(U, M)` on the pro-étale site of `X`, for a topological abelian
group `M`. For `M = ℤ_[ℓ]` this is `X.ellAdicSheaf ℓ` (definitionally, see
`ellAdicSheaf_eq_topologicalSheaf`). -/
noncomputable abbrev topologicalSheaf : Sheaf (ProEt.topology X) Ab.{u} :=
  EllAdicEtaleComparison.topologicalSheaf X M

lemma ellAdicSheaf_eq_topologicalSheaf (ℓ : ℕ) [Fact ℓ.Prime] :
    X.ellAdicSheaf ℓ = topologicalSheaf X ℤ_[ℓ] :=
  EllAdicEtaleComparison.ellAdicSheaf_eq_topologicalSheaf X ℓ

/-- The `ULift` of `topologicalSheaf X M` to `Ab.{u + 1}`. -/
noncomputable abbrev topologicalSheafLifted : Sheaf (ProEt.topology X) Ab.{u + 1} :=
  EllAdicEtaleComparison.topologicalSheafLifted X M

/-- Postcomposition with a continuous additive map, as a morphism of the lifted
sheaves of continuous maps. -/
noncomputable abbrev topologicalSheafLiftedMap {M' : Type} [TopologicalSpace M']
    [AddCommGroup M'] [IsTopologicalAddGroup M'] (f : M →+ M') (hf : Continuous f) :
    topologicalSheafLifted X M ⟶ topologicalSheafLifted X M' :=
  EllAdicEtaleComparison.topologicalSheafLiftedMap X M f hf

end Topological

section Discrete

variable (M : Type) [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]
  [DiscreteTopology M]

/-- The canonical morphism from the constant sheaf with values `M` to the sheaf of
continuous `M`-valued maps, for a discrete abelian group `M`: it is the adjoint of the
map sending `m` to the constant function with value `m` on the terminal object. -/
noncomputable def constantToTopologicalSheafLifted :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} M)) ⟶
      topologicalSheafLifted X M :=
  ((constantSheafAdj (ProEt.topology X) Ab.{u + 1}
    (isTerminalMkIdProEt X)).homEquiv _ _).symm
    (AddCommGrpCat.ofHom
      { toFun := fun m ↦ ULift.up ⟨fun _ ↦ m.down, continuous_const⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl })

/-- **The constant sheaf on the pro-étale site is the sheaf of continuous maps**
(BS, Lemma 4.2.12) for a discrete abelian group `M`. -/
instance isIso_constantToTopologicalSheafLifted :
    IsIso (constantToTopologicalSheafLifted X M) := by
  let F : X.ProEt ⥤ TopCat.{u} :=
    { obj := fun V ↦ TopCat.of V.left
      map := fun f ↦ f.left.base }
  refine Site.isIso_constantToContinuousMapSheaf F (isTerminalMkIdProEt X)
    (AddCommGrpCat.of (ULift.{u + 1} M)) Equiv.ulift (topologicalSheafLifted X M)
    (fun _ ↦ Equiv.ulift) (fun _ _ ↦ rfl) _ (fun _ ↦ rfl)
    (fun V _ ↦ ProEt.bot_mem_topology V) (fun V g ↦ ?_)
  let O : M → V.left.Opens := fun m ↦ ⟨g ⁻¹' {m}, (isOpen_discrete _).preimage g.continuous⟩
  let W : M → X.ProEt := fun m ↦ ProEt.mk ((O m).ι ≫ V.hom)
  let j : ∀ m : M, W m ⟶ V := fun m ↦ MorphismProperty.Over.homMk (O m).ι rfl trivial
  refine ⟨Sieve.generate (Presieve.ofArrows (fun i : ULift.{u} M ↦ W i.down)
      (fun i ↦ j i.down)),
    ProEt.generate_ofArrows_mem_topology _ (fun i ↦ inferInstanceAs (IsOpenImmersion (O i.down).ι))
      (fun x ↦ ⟨ULift.up (g x), ⟨x, rfl⟩, rfl⟩), ?_⟩
  rintro T f ⟨Z, h', l, ⟨k⟩, rfl⟩
  exact ⟨k.down, fun z ↦ ((h'.left.base z).property : g (h'.left.base z).val ∈ ({k.down} : Set M))⟩

/-- The pullback to the pro-étale site of the constant étale sheaf with values `M` is
the sheaf of continuous `M`-valued maps, for `M` discrete. -/
noncomputable def sheafPullbackConstantTopologicalIso :
    (ProEt.sheafPullback X Ab.{u + 1}).obj
        ((constantSheaf X.smallEtaleTopology Ab.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} M))) ≅
      topologicalSheafLifted X M :=
  sheafPullbackConstantIso X (AddCommGrpCat.of (ULift.{u + 1} M)) ≪≫
    asIso (constantToTopologicalSheafLifted X M)

end Discrete

/-- Conjugation intertwines the hom-set transposes of two adjunctions: precomposition
with the conjugate of `β` transposes to postcomposition with `β`. -/
private lemma conjugateEquiv_symm_app_comp_homEquiv_symm
    {C : Type*} [Category C] {D : Type*} [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (β : R₁ ⟶ R₂) {X : C} {Y : D} (g : X ⟶ R₁.obj Y) :
    ((conjugateEquiv adj₁ adj₂).symm β).app X ≫ (adj₁.homEquiv X Y).symm g =
      (adj₂.homEquiv X Y).symm (g ≫ β.app Y) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc, conjugateEquiv_counit_symm adj₁ adj₂ β Y, ← Category.assoc,
    ← NatTrans.naturality, Category.assoc]

/-- The canonical morphism `EllAdicEtaleComparison.pullbackConstantToTopological` from
the pullback of the constant étale sheaf to the sheaf of continuous functions agrees
with the comparison isomorphism `ProEt.sheafPullbackConstantTopologicalIso`. -/
lemma pullbackConstantToTopological_eq (M : Type) [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [DiscreteTopology M] :
    EllAdicEtaleComparison.pullbackConstantToTopological X M =
      (sheafPullbackConstantTopologicalIso X M).hom := by
  have h := conjugateEquiv_symm_app_comp_homEquiv_symm
    (constantSheafAdj (ProEt.topology X) Ab.{u + 1} (isTerminalMkIdProEt X))
    ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
      ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
        (ProEt.topology X)))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _)).inv
    (X := AddCommGrpCat.of (ULift.{u + 1} M))
    (Y := topologicalSheafLifted X M)
    (g := AddCommGrpCat.ofHom
      { toFun := fun m ↦ ULift.up ⟨fun _ ↦ m.down, continuous_const⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl })
  simp only [NatIso.ofComponents_inv_app, Iso.refl_inv, Category.comp_id] at h
  rw [Adjunction.comp_homEquiv] at h
  simp only [Equiv.symm_trans_apply] at h
  have h1 : (sheafPullbackConstantTopologicalIso X M).hom =
      (sheafPullbackConstantIso X (AddCommGrpCat.of (ULift.{u + 1} M))).hom ≫
        constantToTopologicalSheafLifted X M := rfl
  rw [h1]
  exact h.symm

/-- The canonical morphism `EllAdicEtaleComparison.pullbackConstantComparison` from the
constant pro-étale sheaf to the pullback of the constant étale sheaf agrees with the
inverse of the comparison isomorphism `ProEt.sheafPullbackConstantIso`. -/
lemma pullbackConstantComparison_eq (M : AddCommGrpCat.{u + 1}) :
    EllAdicEtaleComparison.pullbackConstantComparison X M =
      (sheafPullbackConstantIso X M).inv := by
  have h := unit_conjugateEquiv_symm
    ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
      ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
        (ProEt.topology X)))
    (constantSheafAdj (ProEt.topology X) Ab.{u + 1} (isTerminalMkIdProEt X))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _)).hom M
  simp only [NatIso.ofComponents_hom_app, Iso.refl_hom] at h
  have h2 : (constantSheafAdj (ProEt.topology X) Ab.{u + 1}
      (isTerminalMkIdProEt X)).homEquiv M _
      (((conjugateEquiv ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1}
        (isTerminalMkId X)).comp ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1}
          X.smallEtaleTopology (ProEt.topology X)))
        (constantSheafAdj (ProEt.topology X) Ab.{u + 1}
          (isTerminalMkIdProEt X))).symm
        (NatIso.ofComponents (fun _ ↦ Iso.refl _)).hom).app M) =
      ((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
        ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
          (ProEt.topology X))).unit.app M := by
    rw [Adjunction.homEquiv_unit]
    exact h.symm
  have E : (sheafPullbackConstantIso X M).inv =
      ((constantSheafAdj (ProEt.topology X) Ab.{u + 1}
        (isTerminalMkIdProEt X)).homEquiv M _).symm
        (((constantSheafAdj X.smallEtaleTopology Ab.{u + 1} (isTerminalMkId X)).comp
          ((toProEtale X).sheafAdjunctionContinuous Ab.{u + 1} X.smallEtaleTopology
            (ProEt.topology X))).unit.app M) := by
    rw [← h2, Equiv.symm_apply_apply]
    rfl
  rw [E, Adjunction.comp_unit_app]
  rfl

instance (M : Type) [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]
    [DiscreteTopology M] :
    IsIso (EllAdicEtaleComparison.pullbackConstantToTopological X M) := by
  rw [pullbackConstantToTopological_eq]
  infer_instance

instance (M : AddCommGrpCat.{u + 1}) :
    IsIso (EllAdicEtaleComparison.pullbackConstantComparison X M) := by
  rw [pullbackConstantComparison_eq]
  infer_instance

end ProEt

end AlgebraicGeometry.Scheme
