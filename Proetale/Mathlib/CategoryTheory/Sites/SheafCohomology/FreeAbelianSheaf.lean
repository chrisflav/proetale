/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Free abelian sheaves on objects of a site

For a site `(C, J)` we define the free abelian sheaf functor sending `U : C` to the
sheafification of the free abelian group presheaf on the (universe-lifted) presheaf
represented by `U`. This is the composite appearing in mathlib's
`Sheaf.cohomologyPresheafFunctor`, generalized to arbitrary coefficient universe `max w v`.

We provide the basic "sections" adjunction (`freeAbelianSheafHomEquiv`), together with the
compatibility of sheaf pullback along a continuous functor with sheafification, free abelian
sheaves, and constant sheaves.
-/

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory Limits Opposite

namespace CategoryTheory

section Basic

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) [HasWeakSheafify J AddCommGrpCat.{max w v}]

/-- The free abelian sheaf functor, sending `U : C` to the sheafification of the
free abelian group presheaf on the (universe-lifted) presheaf represented by `U`.
This is the composite appearing in `Sheaf.cohomologyPresheafFunctor`. -/
noncomputable def freeAbelianSheafFunctor : C ⥤ Sheaf J AddCommGrpCat.{max w v} :=
  uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J _

variable {J}

/-- Morphisms from the free abelian sheaf on `U` to a sheaf `F` are sections of `F`
over `U`. -/
noncomputable def freeAbelianSheafHomEquiv {U : C} {F : Sheaf J AddCommGrpCat.{max w v}} :
    ((freeAbelianSheafFunctor.{w} J).obj U ⟶ F) ≃
      ((sheafToPresheaf J _).obj F ⋙ forget AddCommGrpCat.{max w v}).obj (op U) :=
  ((sheafificationAdjunction J _).homEquiv _ _).trans <|
    (((Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj.{max w v}).homEquiv _ _).trans
      uliftYonedaEquiv)

end Basic

section PullbackCompatibility

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [G.IsContinuous J K]

section Presheaf

variable (A : Type*) [Category A] [HasWeakSheafify J A] [HasWeakSheafify K A]
  [∀ F : Cᵒᵖ ⥤ A, G.op.HasLeftKanExtension F]
  [(G.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- Sheafification commutes with pullback of (pre)sheaves: sheafifying and then pulling
back is the same as left Kan extending and then sheafifying. -/
noncomputable def presheafToSheafCompSheafPullbackIso :
    presheafToSheaf J A ⋙ G.sheafPullback A J K ≅ G.op.lan ⋙ presheafToSheaf K A :=
  ((conjugateIsoEquiv
      ((sheafificationAdjunction J A).comp (G.sheafAdjunctionContinuous A J K))
      ((G.op.lanAdjunction A).comp (sheafificationAdjunction K A))).symm
    (G.sheafPushforwardContinuousCompSheafToPresheafIso A J K)).symm

end Presheaf

section Free

variable [∀ F : Cᵒᵖ ⥤ Type (max w v₁ v₂), G.op.HasLeftKanExtension F]
  [∀ F : Cᵒᵖ ⥤ AddCommGrpCat.{max w v₁ v₂}, G.op.HasLeftKanExtension F]

/-- Forming free abelian group presheaves commutes with left Kan extension. -/
noncomputable def whiskeringFreeCompLanIso :
    (Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.free.{max w v₁ v₂} ⋙ G.op.lan ≅
      G.op.lan ⋙ (Functor.whiskeringRight Dᵒᵖ _ _).obj AddCommGrpCat.free.{max w v₁ v₂} :=
  ((conjugateIsoEquiv
      ((Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj).comp (G.op.lanAdjunction _))
      ((G.op.lanAdjunction _).comp (Adjunction.whiskerRight Dᵒᵖ AddCommGrpCat.adj))).symm
    (NatIso.ofComponents fun _ ↦ Iso.refl _)).symm

variable [HasWeakSheafify J AddCommGrpCat.{max w v₁ v₂}]
  [HasWeakSheafify K AddCommGrpCat.{max w v₁ v₂}]
  [(G.sheafPushforwardContinuous AddCommGrpCat.{max w v₁ v₂} J K).IsRightAdjoint]

/-- The free abelian sheaf functor commutes with sheaf pullback. -/
noncomputable def freeAbelianSheafFunctorCompSheafPullbackIso :
    freeAbelianSheafFunctor.{max w v₂} J ⋙ G.sheafPullback AddCommGrpCat.{max w v₁ v₂} J K ≅
      G ⋙ freeAbelianSheafFunctor.{max w v₁} K :=
  Functor.isoWhiskerLeft
      (uliftYoneda.{max w v₂} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free)
      (presheafToSheafCompSheafPullbackIso G J K _) ≪≫
    Functor.isoWhiskerLeft uliftYoneda.{max w v₂}
      (Functor.isoWhiskerRight (whiskeringFreeCompLanIso.{w} G) (presheafToSheaf K _)) ≪≫
    Functor.isoWhiskerRight (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{w} G).symm
      ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf K _)

end Free

section Constant

variable (A : Type*) [Category A] [HasWeakSheafify J A] [HasWeakSheafify K A]
  [(G.sheafPushforwardContinuous A J K).IsRightAdjoint]
  {T : C} (hT : IsTerminal T) (hT' : IsTerminal (G.obj T))

/-- If `G` preserves the terminal object, the constant sheaf functor commutes with
sheaf pullback along `G`. -/
noncomputable def constantSheafCompSheafPullbackIso :
    constantSheaf J A ⋙ G.sheafPullback A J K ≅ constantSheaf K A :=
  ((conjugateIsoEquiv
      ((constantSheafAdj J A hT).comp (G.sheafAdjunctionContinuous A J K))
      (constantSheafAdj K A hT')).symm
    (NatIso.ofComponents fun _ ↦ Iso.refl _)).symm

end Constant

end PullbackCompatibility

end CategoryTheory
