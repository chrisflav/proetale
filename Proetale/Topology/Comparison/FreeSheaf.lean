/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.CategoryTheory.Sites.SheafCohomology.FreeAbelianSheaf
import Definitions

/-!
# Pullback of free abelian sheaves along the inclusion of the étale site

We show that the sheaf pullback along `toProEtale S : S.Etale ⥤ S.ProEt` is compatible
with forming free abelian sheaves on representable presheaves, and that it sends
constant sheaves to constant sheaves.

The main results are:

- `AlgebraicGeometry.Scheme.ProEt.sheafPullbackCompFreeIso`: pulling back the free abelian
  sheaf on `U : S.Etale` yields the free abelian sheaf on `(toProEtale S).obj U`,
  functorially in `U`.
- `AlgebraicGeometry.Scheme.ProEt.sheafPullbackConstantIso`: pulling back the constant
  sheaf with values `M` yields the constant sheaf with values `M`.

All isomorphisms are obtained from uniqueness of left adjoints, via
`CategoryTheory.conjugateIsoEquiv`.
-/

universe u₁

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u₁})

namespace ProEt

/-- Pulling back free abelian sheaves on the small étale site of `S` to the pro-étale
site of `S` yields free abelian sheaves, functorially. -/
noncomputable def sheafPullbackCompFreeIso :
    freeAbelianSheafFunctor.{u₁ + 1} (smallEtaleTopology S) ⋙
        ProEt.sheafPullback S AddCommGrpCat.{u₁ + 1} ≅
      toProEtale S ⋙ freeAbelianSheafFunctor.{u₁ + 1} (ProEt.topology S) :=
  freeAbelianSheafFunctorCompSheafPullbackIso.{u₁ + 1} (toProEtale S) _ _

/-- The pullback of the free abelian sheaf on `U : S.Etale` to the pro-étale site of `S`
is the free abelian sheaf on `(toProEtale S).obj U`. -/
noncomputable def sheafPullbackFreeIso (U : S.Etale) :
    (ProEt.sheafPullback S AddCommGrpCat.{u₁ + 1}).obj
        ((freeAbelianSheafFunctor.{u₁ + 1} (smallEtaleTopology S)).obj U) ≅
      (freeAbelianSheafFunctor.{u₁ + 1} (ProEt.topology S)).obj ((toProEtale S).obj U) :=
  (sheafPullbackCompFreeIso S).app U

/-- `S` with the identity is a terminal object of the small étale site of `S`. -/
noncomputable def isTerminalMkId :
    IsTerminal (MorphismProperty.Over.mk ⊤ (𝟙 S) (MorphismProperty.id_mem _ S) : S.Etale) :=
  MorphismProperty.Over.mkIdTerminal _ _

/-- The image of the terminal object of the small étale site of `S` in the pro-étale
site of `S` is terminal. -/
noncomputable def isTerminalMkIdProEt :
    IsTerminal ((toProEtale S).obj
      (MorphismProperty.Over.mk ⊤ (𝟙 S) (MorphismProperty.id_mem _ S))) :=
  MorphismProperty.Over.mkIdTerminal @WeaklyEtale S

/-- Pulling back constant sheaves on the small étale site of `S` to the pro-étale site
of `S` yields constant sheaves, functorially. -/
noncomputable def sheafPullbackCompConstantIso :
    constantSheaf (smallEtaleTopology S) AddCommGrpCat.{u₁ + 1} ⋙
        ProEt.sheafPullback S AddCommGrpCat.{u₁ + 1} ≅
      constantSheaf (ProEt.topology S) AddCommGrpCat.{u₁ + 1} :=
  constantSheafCompSheafPullbackIso (toProEtale S) _ _ _
    (isTerminalMkId S) (isTerminalMkIdProEt S)

/-- The pullback of the constant sheaf with values `M` on the small étale site of `S`
to the pro-étale site of `S` is the constant sheaf with values `M`. -/
noncomputable def sheafPullbackConstantIso (M : AddCommGrpCat.{u₁ + 1}) :
    (ProEt.sheafPullback S AddCommGrpCat.{u₁ + 1}).obj
        ((constantSheaf (smallEtaleTopology S) _).obj M) ≅
      (constantSheaf (ProEt.topology S) _).obj M :=
  (sheafPullbackCompConstantIso S).app M

end ProEt

end AlgebraicGeometry.Scheme
