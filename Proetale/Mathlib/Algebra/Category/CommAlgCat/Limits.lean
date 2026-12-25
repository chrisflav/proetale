import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.Algebra.Category.AlgCat.FilteredColimits
import Proetale.Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct

universe u

open CategoryTheory Limits
open scoped MonoidalCategory

namespace CommAlgCat

variable {R : Type u} [CommRing R]

private lemma inl_whiskerLeft (M : CommAlgCat R) {X Y : CommAlgCat R} (f : X ⟶ Y) :
    (binaryCofan M X).inl ≫ (M ◁ f) = (binaryCofan M Y).inl := by
  apply CommAlgCat.hom_ext; ext x; simp [binaryCofan, whiskerLeft_hom]

private lemma inr_whiskerLeft (M : CommAlgCat R) {X Y : CommAlgCat R} (f : X ⟶ Y) :
    (binaryCofan M X).inr ≫ (M ◁ f) = f ≫ (binaryCofan M Y).inr := by
  apply CommAlgCat.hom_ext; ext x; simp [binaryCofan, whiskerLeft_hom]

/-- Tensoring on the left with a commutative `R`-algebra preserves all connected colimits,
because `M ⊗[R] -` is the binary coproduct `M ⨿ -` in `CommAlgCat R`. -/
instance preservesColimitsOfShape_tensorLeft
    {J : Type*} [Category J] [IsConnected J] (M : CommAlgCat R) :
    PreservesColimitsOfShape J (MonoidalCategory.tensorLeft M) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨by
    let leftCocone (s : Cocone (K ⋙ MonoidalCategory.tensorLeft M)) :
        Cocone ((Functor.const J).obj M) :=
      { pt := s.pt
        ι :=
          { app := fun j ↦ (binaryCofan M (K.obj j)).inl ≫ s.ι.app j
            naturality := fun j j' u ↦ by
              simpa [← inl_whiskerLeft M (K.map u)] using
                congrArg ((binaryCofan M (K.obj j)).inl ≫ ·) (s.w u) } }
    let rightCocone (s : Cocone (K ⋙ MonoidalCategory.tensorLeft M)) : Cocone K :=
      { pt := s.pt
        ι :=
          { app := fun j ↦ (binaryCofan M (K.obj j)).inr ≫ s.ι.app j
            naturality := fun j j' u ↦ by
              have h := congrArg ((binaryCofan M (K.obj j)).inr ≫ ·) (s.w u)
              change (binaryCofan M (K.obj j)).inr ≫ (M ◁ K.map u) ≫ s.ι.app j' =
                (binaryCofan M (K.obj j)).inr ≫ s.ι.app j at h
              rw [← Category.assoc, inr_whiskerLeft, Category.assoc] at h
              simpa using h } }
    let descFun (s : Cocone (K ⋙ MonoidalCategory.tensorLeft M)) :
        ((MonoidalCategory.tensorLeft M).mapCocone c).pt ⟶ s.pt :=
      (binaryCofanIsColimit M c.pt).desc
        (BinaryCofan.mk ((isColimitConstCocone J M).desc (leftCocone s))
          (hc.desc (rightCocone s)))
    have hdesc_inl (s) : (binaryCofan M c.pt).inl ≫ descFun s =
        (isColimitConstCocone J M).desc (leftCocone s) :=
      (binaryCofanIsColimit M c.pt).fac _ ⟨WalkingPair.left⟩
    have hdesc_inr (s) : (binaryCofan M c.pt).inr ≫ descFun s = hc.desc (rightCocone s) :=
      (binaryCofanIsColimit M c.pt).fac _ ⟨WalkingPair.right⟩
    refine ⟨descFun, fun s j ↦ ?_, fun s m hm ↦ ?_⟩
    · refine BinaryCofan.IsColimit.hom_ext (binaryCofanIsColimit M (K.obj j)) ?_ ?_
      · change (binaryCofan M (K.obj j)).inl ≫ (M ◁ (c.ι.app j : K.obj j ⟶ c.pt)) ≫ descFun s =
          (binaryCofan M (K.obj j)).inl ≫ s.ι.app j
        rw [← Category.assoc, inl_whiskerLeft]
        dsimp only [Functor.const_obj_obj]
        rw [hdesc_inl]
        exact (isColimitConstCocone J M).fac (leftCocone s) j
      · change (binaryCofan M (K.obj j)).inr ≫ (M ◁ (c.ι.app j : K.obj j ⟶ c.pt)) ≫ descFun s =
          (binaryCofan M (K.obj j)).inr ≫ s.ι.app j
        rw [← Category.assoc, inr_whiskerLeft, Category.assoc]
        dsimp only [Functor.const_obj_obj]
        rw [hdesc_inr]
        exact hc.fac (rightCocone s) j
    · refine BinaryCofan.IsColimit.hom_ext (binaryCofanIsColimit M c.pt) ?_ ?_
      · rw [hdesc_inl]
        refine (isColimitConstCocone J M).uniq (leftCocone s) _ fun j ↦ ?_
        have h := congrArg ((binaryCofan M (K.obj j)).inl ≫ ·) (hm j)
        change (binaryCofan M (K.obj j)).inl ≫ (M ◁ c.ι.app j) ≫ m =
          (binaryCofan M (K.obj j)).inl ≫ s.ι.app j at h
        rw [← Category.assoc, inl_whiskerLeft] at h
        simpa [leftCocone] using h
      · rw [hdesc_inr]
        refine hc.hom_ext fun j ↦ ?_
        rw [hc.fac (rightCocone s) j]
        have h := congrArg ((binaryCofan M (K.obj j)).inr ≫ ·) (hm j)
        change (binaryCofan M (K.obj j)).inr ≫ (M ◁ c.ι.app j) ≫ m =
          (binaryCofan M (K.obj j)).inr ≫ s.ι.app j at h
        rw [← Category.assoc, inr_whiskerLeft, Category.assoc] at h
        simpa [rightCocone] using h⟩⟩

instance preservesColimitsOfShape_tensorLeft_of_isFiltered
    {J : Type*} [Category J] [IsFiltered J] (M : CommAlgCat R) :
    PreservesColimitsOfShape J (MonoidalCategory.tensorLeft M) :=
  have := IsFiltered.isConnected J
  inferInstance

private lemma preservesFilteredColimitsOfSize_forget₂
    {C D : Type*} [Category C] [Category D]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC]
    {FD : D → D → Type*} {CD : D → Type u} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
    [ConcreteCategory.{u} D FD]
    [HasForget₂ C D]
    [PreservesFilteredColimitsOfSize.{u, u} (forget C)]
    [PreservesFilteredColimitsOfSize.{u, u} (forget D)]
    [(forget D).ReflectsIsomorphisms]
    (hD : ∀ (J : Type u) [SmallCategory J] [IsFiltered J], HasColimitsOfShape J D) :
    PreservesFilteredColimitsOfSize.{u, u} (forget₂ C D) where
  preserves_filtered_colimits J _ _ := by
    have : HasColimitsOfShape J D := hD J
    have : PreservesColimitsOfShape J (forget D) :=
      PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
    have : ReflectsColimitsOfShape J (forget D) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms (J := J) (G := forget D)
    have hpres : PreservesColimitsOfShape J (forget C) :=
      PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
    have : PreservesColimitsOfShape J (forget₂ C D ⋙ forget D) :=
      (HasForget₂.forget_comp (C := C) (D := D)).symm ▸ hpres
    exact preservesColimitsOfShape_of_reflects_of_preserves (forget₂ C D) (forget D)

-- `forget₂ (CommAlgCat R) CommRingCat` preserves filtered colimits because it factors as
-- `(commAlgCatEquivUnder R).functor ⋙ Under.forget R`, where the equivalence preserves all
-- colimits and `Under.forget` preserves connected (hence filtered) colimits.
instance preservesFilteredColimitsOfSize_forget_commRingCat :
    PreservesFilteredColimitsOfSize.{u, u} (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) where
  preserves_filtered_colimits J _ _ := by
    have : IsConnected J := IsFiltered.isConnected J
    exact (inferInstance :
      PreservesColimitsOfShape J
        ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
          Under.forget (CommRingCat.of R)))

instance preservesFilteredColimitsOfSize_forget (R : Type u) [CommRing R] :
    PreservesFilteredColimitsOfSize.{u, u} (forget (CommAlgCat.{u} R)) :=
  HasForget₂.forget_comp (C := CommAlgCat.{u} R) (D := CommRingCat.{u}) ▸
    (Limits.comp_preservesFilteredColimits
        (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
        (forget CommRingCat.{u}) : PreservesFilteredColimitsOfSize.{u, u} _)

instance preservesFilteredColimitsOfSize_forget_algCat (R : Type u) [CommRing R] :
    PreservesFilteredColimitsOfSize.{u, u} (forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R)) :=
  preservesFilteredColimitsOfSize_forget₂ (fun _ _ _ ↦ inferInstance)

instance preservesLimitsOfSize_forget (R : Type u) [CommRing R] :
    PreservesLimitsOfSize.{u, u} (forget (CommAlgCat.{u} R)) := by
  have hfunctor : forget₂ (CommAlgCat.{u} R) CommRingCat.{u} =
      (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙ Under.forget (CommRingCat.of R) := rfl
  have : PreservesLimitsOfSize.{u, u} (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
    rw [hfunctor]
    infer_instance
  have h : forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙ forget CommRingCat.{u} =
      forget (CommAlgCat.{u} R) := HasForget₂.forget_comp
  rw [← h]
  infer_instance

instance : ReflectsFilteredColimitsOfSize.{u, u} (forget (CommAlgCat.{u} R)) where
  reflects_filtered_colimits _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms

instance : IsIPC.{u} (CommAlgCat.{u} R) :=
  .of_preservesFilteredColimitsOfSize (forget (CommAlgCat.{u} R))

section Pi

variable {ι : Type u} (S : ι → CommAlgCat.{u} R)

/-- The fan given by the type theoretic product. -/
@[simps! pt]
def piFan : Fan S :=
  Fan.mk (.of R (∀ i, S i)) fun i ↦ ofHom <| Pi.evalAlgHom _ _ i

/-- The categorical product of `R`-algebras is the type theoretic product. -/
def isLimitPiFan : IsLimit (piFan S) where
  lift s := ofHom <| AlgHom.pi (fun i ↦ (s.π.app ⟨i⟩).hom)
  fac s := fun ⟨i⟩ ↦ by
    apply CommAlgCat.hom_ext
    ext x
    rfl
  uniq s m hm := by
    apply CommAlgCat.hom_ext
    ext x
    funext i
    have hi := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm ⟨i⟩)) x
    simp only [Functor.const_obj_obj, Discrete.functor_obj_eq_as,
      ConcreteCategory.hom_ofHom] at hi ⊢
    exact hi

end Pi

end CommAlgCat

instance AlgCat.preservesFilteredColimitsOfSize_forget_moduleCat (R : Type u) [CommRing R] :
    PreservesFilteredColimitsOfSize.{u, u} (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) :=
  CommAlgCat.preservesFilteredColimitsOfSize_forget₂ (fun _ _ _ ↦ inferInstance)
