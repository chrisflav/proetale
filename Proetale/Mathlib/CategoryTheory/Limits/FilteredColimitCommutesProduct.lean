import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

universe w

namespace CategoryTheory

@[simps!]
def Functor.piCompIso {I : Type*} {C D E : I → Type*} [∀ i, Category* (C i)]
    [∀ i, Category* (D i)] [∀ i, Category* (E i)] (F : ∀ i, C i ⥤ D i) (G : ∀ i, D i ⥤ E i) :
    Functor.pi (fun i ↦ F i ⋙ G i) ≅ Functor.pi F ⋙ Functor.pi G :=
  NatIso.ofComponents (fun a ↦ Pi.isoMk fun i ↦ Iso.refl _)

namespace Limits

variable (ι : Type*) {C : Type*} [Category* C]

@[simps!]
noncomputable
def Pi.functorCompIso {D : Type*} [Category* D] (F : C ⥤ D) [PreservesLimitsOfShape (Discrete ι) F]
    [HasProductsOfShape ι C] [HasProductsOfShape ι D] :
    Pi.functor ι ⋙ F ≅ Functor.pi (fun _ ↦ F) ⋙ Pi.functor ι :=
  NatIso.ofComponents (fun a ↦ PreservesProduct.iso F a) fun {a b} f ↦ by
    apply Pi.hom_ext
    intro i
    suffices h : F.map (map f) ≫ F.map (π b i) = F.map (π a i) ≫ F.map (f i) by simpa [Functor.pi]
    rw [← F.map_comp, Pi.map_π]
    simp

variable {ι}
variable [HasProductsOfShape ι C] {J : ι → Type*} [∀ i, Category* (J i)]

lemma IsIPC.of_isIPCOfShape [HasProducts.{w} C] [HasFilteredColimitsOfSize.{w, w} C]
    (h : ∀ (ι : Type w), IsIPCOfShape.{w} ι C) :
    IsIPC.{w} C where
  isIPCOfShape ι := h ι

lemma IsIPCOfShape.of_preservesFilteredColimitsOfSize {D : Type*} [Category* D] (F : C ⥤ D)
    {ι : Type*} [HasProductsOfShape ι D] [IsIPCOfShape.{w} ι D] [HasProductsOfShape ι C]
    [PreservesFilteredColimitsOfSize.{w, w} F] [PreservesLimitsOfShape (Discrete ι) F]
    -- TODO: this assumption is seemingly hard for typeclass search
    [∀ (J : ι → Type w) [∀ i, SmallCategory (J i)] [∀ i, IsFiltered (J i)],
      ReflectsColimitsOfShape (∀ i, J i) F] :
    IsIPCOfShape.{w} ι C where
  nonempty_isColimit J _ _ D c hc := by
    obtain ⟨h⟩ := IsIPCOfShape.nonempty_isColimit (fun i ↦ isColimitOfPreserves F (hc i))
    constructor
    apply isColimitOfReflects F
    refine IsColimit.equivOfNatIsoOfIso ?_ _ _ ?_ h
    · exact Functor.isoWhiskerRight (Functor.piCompIso _ _) _ ≪≫
        (Functor.associator _ _ _) ≪≫
        (Functor.isoWhiskerLeft _ <| (Pi.functorCompIso _ _).symm) ≪≫
        (Functor.associator _ _ _).symm
    · refine Cocone.ext (PreservesProduct.iso F _).symm ?_
      intro a
      dsimp
      simp only [Category.id_comp, Category.comp_id, Category.assoc]
      rw [← cancel_mono (PreservesProduct.iso F _).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply Pi.hom_ext
      intro i
      simp [Functor.pi, NatTrans.pi, ← Functor.map_comp]

lemma IsIPC.of_preservesFilteredColimitsOfSize {D : Type*} [Category* D] (F : C ⥤ D)
    [HasProducts D] [HasFilteredColimitsOfSize.{w, w} D] [IsIPC.{w} D]
    [HasProducts C] [HasFilteredColimitsOfSize.{w, w} C]
    [PreservesFilteredColimitsOfSize.{w, w} F] [PreservesLimitsOfSize.{w, w} F]
    [ReflectsFilteredColimitsOfSize.{w, w} F] :
    IsIPC.{w} C :=
  .of_isIPCOfShape fun ι ↦ by
    convert IsIPCOfShape.of_preservesFilteredColimitsOfSize.{w} F
    · infer_instance
    · infer_instance
    · intro J
      infer_instance

end Limits

end CategoryTheory
