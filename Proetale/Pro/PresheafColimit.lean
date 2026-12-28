/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Sites.Continuous
import Proetale.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Proetale.Pro.Basic

/-!
# Presheaf pushforward preserves certain colimit

In this file we show that under certain compactness assumptions,
the presheaf pushforward preserves filtered colimits.

Instead of considering presheafs, we consider arbitrary left Kan extensions.
-/

universe w u

open CategoryTheory MorphismProperty Limits

namespace CategoryTheory

lemma IsFinitelyPresentable.exists_eq_of_isColimit_self {C : Type*} [Category* C]
    {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ C} {c : Cocone D}
    (hc : IsColimit c) {X : C} [IsFinitelyPresentable.{w} X]
    {i : J} (f g : X ⟶ D.obj i) (h : f ≫ c.ι.app i = g ≫ c.ι.app i) :
    ∃ (j : J) (a : i ⟶ j), f ≫ D.map a = g ≫ D.map a :=
  exists_eq_of_preservesColimit_coyoneda_self hc _ _ h

section

-- `F` is a presheaf
-- `L` is a continuous functor
variable {C D E A : Type*} [Category* C] [Category* D] [Category* A] [Category* E]
    (L : C ⥤ D) (F : C ⥤ A) [∀ (F : C ⥤ A), L.HasPointwiseLeftKanExtension F]
    (R : E ⥤ D)

variable {J : Type w} [SmallCategory J] (K : J ⥤ C) [IsFiltered J]
variable {c : Cocone (K ⋙ L)} (hc : IsColimit c)

include hc in
lemma final_costructuredArrowLift_of_isFinitelyPresentable
    [∀ X : C, PreservesColimit (K ⋙ L) (coyoneda.obj (.op <| L.obj X))] [L.Full] [L.Faithful] :
    (CostructuredArrow.lift _ c.ι).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro d
    obtain ⟨j, p, hp⟩ := exists_hom_of_preservesColimit_coyoneda hc d.hom
    use j
    exact ⟨CostructuredArrow.homMk (L.preimage p)⟩
  · intro d j s s'
    obtain ⟨k, a, heq⟩ := exists_eq_of_preservesColimit_coyoneda_self hc (L.map s.left)
        (L.map s'.left) <| by
      trans d.hom
      · simpa using CostructuredArrow.w s
      · simpa using (CostructuredArrow.w s').symm
    refine ⟨k, a, ?_⟩
    ext
    exact L.map_injective (by simpa using heq)

variable [∀ X : C, PreservesColimit (K ⋙ L) (coyoneda.obj (.op <| L.obj X))] [L.Full] [L.Faithful]

include hc in
lemma hasColimit_of_isFinitelyPresentable : HasColimit (K ⋙ F) := by
  rw [← CostructuredArrow.lift_forget _ c.ι]
  suffices HasColimit (CostructuredArrow.lift K c.ι ⋙ CostructuredArrow.proj L c.pt ⋙ F) by
    exact hasColimit_of_iso (Functor.associator _ _ _)
  have := final_costructuredArrowLift_of_isFinitelyPresentable _ _ hc
  exact Functor.Final.comp_hasColimit _

variable (c) in
@[simps]
noncomputable def cocone : Cocone (K ⋙ F) where
  pt := (L.leftKanExtension F).obj c.pt
  ι :=
    Functor.whiskerLeft K (L.leftKanExtensionUnit F) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight c.ι _ ≫
    (Functor.constComp _ _ _).hom

include L F

noncomputable def isColimitCocone : IsColimit (cocone L F K c) := by
  have : HasColimit (K ⋙ F) := hasColimit_of_isFinitelyPresentable _ _ _ hc
  have : HasColimit ((CostructuredArrow.lift K c.ι ⋙ CostructuredArrow.proj L c.pt) ⋙ F) := this
  have := final_costructuredArrowLift_of_isFinitelyPresentable _ _ hc
  let e : colimit (K ⋙ F) ⟶ _ :=
    (HasColimit.isoOfNatIso
      (Functor.associator (CostructuredArrow.lift K c.ι) (CostructuredArrow.proj L c.pt) _)).hom ≫
      colimit.pre _ _ ≫
      (Functor.leftKanExtensionObjIsoColimit L F c.pt).inv
  have heq : e = colimit.desc _ (cocone L F K c) :=
    colimit.hom_ext fun j ↦ by simp [e]; rfl
  suffices IsIso (colimit.desc _ (cocone L F K c)) by
    convert IsColimit.ofPointIso (colimit.isColimit <| K ⋙ F)
    assumption
  rw [← heq]
  infer_instance

instance : PreservesColimit (K ⋙ L) (L.leftKanExtension F) := by
  constructor
  intro c hc
  let natIso : K ⋙ L ⋙ L.leftKanExtension F ≅ K ⋙ F :=
    Functor.isoWhiskerLeft K (asIso <| (L.lanAdjunction A).unit.app F).symm
  refine ⟨?_⟩
  refine IsColimit.equivOfNatIsoOfIso natIso.symm (cocone L F K c)
      ((L.leftKanExtension F).mapCocone c) ?_ ?_
  · refine Cocone.ext (Iso.refl _) ?_
    intro j
    simp [natIso]
    rfl
  · exact isColimitCocone _ _ _ hc

end

section RelativeFilteredColimits

open Opposite

/-- Given a commutative square `i ⋙ ι_D ≅ ι_C ⋙ u` where `u` is full and faithful and
`ι_D` preserves cofiltered limits of shape `I`, if `yoneda.obj (u.obj X)` sends every
cofiltered limit cone `c` in `D₀` factoring through `i` (pushed along `ι_D`) to a colimit
cocone, then the restricted left Kan extension `ι_D.op ⋙ u.op.lan.obj F` preserves
relative filtered colimits along `i`. -/
lemma Functor.PreservesRelativeFilteredColimits.of_lan_comp
    {C₀ D₀ C D A : Type*} [Category* C₀] [Category* D₀] [Category* C] [Category* D] [Category* A]
    (i : C₀ ⥤ D₀) (ι_C : C₀ ⥤ C) (ι_D : D₀ ⥤ D) (u : C ⥤ D)
    (e : i ⋙ ι_D ≅ ι_C ⋙ u)
    [u.Full] [u.Faithful]
    [PreservesCofilteredLimitsOfSize.{w, w} ι_D]
    (F : Cᵒᵖ ⥤ A)
    [∀ (G : Cᵒᵖ ⥤ A), u.op.HasPointwiseLeftKanExtension G]
    (hyon : ∀ {I : Type w} [SmallCategory I] [IsCofiltered I] (K : I ⥤ C₀)
      (c : Cone (K ⋙ i)), IsLimit c → ∀ (X : C),
      IsColimit ((yoneda.obj (u.obj X)).mapCocone (ι_D.mapCone c).op)) :
    Functor.PreservesRelativeFilteredColimits.{w} i (ι_D.op ⋙ u.op.lan.obj F) := by
  constructor
  intro I _ _ K c hc
  have hc₁ : IsLimit (ι_D.mapCone c) := isLimitOfPreserves ι_D hc
  have eDiag : (K ⋙ i) ⋙ ι_D ≅ (K ⋙ ι_C) ⋙ u :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K e ≪≫ (Functor.associator _ _ _).symm
  have eOp : (K ⋙ ι_C).op ⋙ u.op ≅ ((K ⋙ i) ⋙ ι_D).op :=
    (Functor.opComp _ _).symm ≪≫ NatIso.op eDiag
  have hpres : ∀ (X : Cᵒᵖ),
      PreservesColimit ((K ⋙ ι_C).op ⋙ u.op) (coyoneda.obj (op (u.op.obj X))) := by
    intro X
    have hco : IsColimit ((coyoneda.obj (op (u.op.obj X))).mapCocone (ι_D.mapCone c).op) :=
      IsColimit.mapCoconeEquiv (Coyoneda.objOpOp _).symm (hyon K c hc X.unop)
    let : PreservesColimit ((K ⋙ i) ⋙ ι_D).op (coyoneda.obj (op (u.op.obj X))) :=
      preservesColimit_of_preserves_colimit_cocone hc₁.op hco
    exact preservesColimit_of_iso_diagram _ eOp.symm
  let : PreservesColimit ((K ⋙ ι_C).op ⋙ u.op) (u.op.leftKanExtension F) := inferInstance
  let : PreservesColimit ((K ⋙ i) ⋙ ι_D).op (u.op.leftKanExtension F) :=
    preservesColimit_of_iso_diagram _ eOp
  exact ⟨isColimitOfPreserves (u.op.leftKanExtension F) hc₁.op⟩

end RelativeFilteredColimits

end CategoryTheory
