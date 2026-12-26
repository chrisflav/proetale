/-
Copyright (c) 2025 Jiedong Jiang, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang, Christian Merten
-/
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.Sites.Small
import Proetale.Morphisms.WeaklyEtale
import Proetale.Topology.Flat.QuasiCompactTopology

/-!
# The pro-étale site of a scheme

-/

universe u

open CategoryTheory MorphismProperty

namespace AlgebraicGeometry.Scheme

namespace ProEt

variable (X : Scheme.{u})

def zariskiTopology : GrothendieckTopology X.ProEt :=
  X.smallGrothendieckTopology (P := @IsOpenImmersion) (Q := @WeaklyEtale)

lemma zariskiTopology_eq :
    zariskiTopology X =
      Precoverage.toGrothendieck
        (Precoverage.comap (ProEt.forget _ ⋙ Over.forget _) Scheme.zariskiPrecoverage) := by
  refine le_antisymm ?_ ?_
  · intro U S hS
    rw [zariskiTopology, Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
      (P := @IsOpenImmersion) (Q := @WeaklyEtale) X (fun _ _ _ _ ↦ inferInstance)] at hS
    have hS' := (Scheme.mem_toGrothendieck_smallPretopology (P := @IsOpenImmersion)
      (Q := @WeaklyEtale) (X := U) S).mp hS
    choose V f y hf hoi hy using hS'
    refine GrothendieckTopology.superset_covering _ (S := Sieve.generate (Presieve.ofArrows V f))
      (fun _ _ ⟨_, _, _, ⟨x⟩, heq⟩ ↦ heq ▸ S.downward_closed (hf x) _) ?_
    refine Precoverage.generate_mem_toGrothendieck ?_
    simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Functor.comp_obj, Over.forget_obj,
      Functor.comp_map, ProEt.forget_map, Over.forget_map, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x ↦ ⟨x, y x, hy x⟩, hoi⟩
  · rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro U R hR
    obtain ⟨ι, V, f, rfl⟩ := R.exists_eq_ofArrows
    rw [GrothendieckTopology.mem_toPrecoverage_iff, zariskiTopology,
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
        (P := @IsOpenImmersion) (Q := @WeaklyEtale) X (fun _ _ _ _ ↦ inferInstance)]
    apply (Scheme.mem_toGrothendieck_smallPretopology (P := @IsOpenImmersion)
      (Q := @WeaklyEtale) (X := U) _).mpr
    simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Functor.comp_obj, Over.forget_obj,
      Functor.comp_map, ProEt.forget_map, Over.forget_map,
      Scheme.ofArrows_mem_precoverage_iff] at hR
    obtain ⟨hsurj, hoi⟩ := hR
    intro x
    obtain ⟨i, y, hy⟩ := hsurj x
    exact ⟨V i, f i, y, ⟨V i, 𝟙 _, f i, ⟨i⟩, Category.id_comp _⟩, hoi i, hy⟩

lemma zariskiTopology_le_topology : zariskiTopology X ≤ topology X := by
  rw [zariskiTopology_eq, topology]
  exact Precoverage.toGrothendieck_mono fun _ _ hR ↦
    zariskiPrecoverage_le_propQCPrecoverage _ hR

instance : (precoverage X).HasIsos := by
  dsimp [precoverage]
  infer_instance

instance : (precoverage X).IsStableUnderComposition := by
  dsimp [precoverage]
  infer_instance

instance : (precoverage X).IsStableUnderBaseChange := by
  dsimp [precoverage]
  infer_instance

variable {S : Scheme.{u}}

instance {X Y : S.ProEt} (f : X ⟶ Y) : WeaklyEtale f.left :=
  have : WeaklyEtale (f.left ≫ Y.hom) := by simp [X.prop]
  .of_comp _ Y.hom

end ProEt

end AlgebraicGeometry.Scheme
