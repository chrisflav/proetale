/-
Copyright (c) 2025 Jiedong Jiang, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang, Christian Merten
-/
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.Sites.Small
import Proetale.Morphisms.WeaklyEtale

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
