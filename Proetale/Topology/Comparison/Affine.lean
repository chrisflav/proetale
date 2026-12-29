/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Pro.SiteComparison
import Proetale.Topology.Comparison.AffineProEt

/-!
# Relative limit presentations and sheaf comparison on the affine pro-étale site

In this file we specialize the general affine pro-`P` site theory
(`Proetale/Topology/ProSite.lean`) and abstract pro-site comparison
(`Proetale/Pro/SiteComparison.lean`) to `P = @Etale` and `W = @WeaklyEtale`:

- `AffineEtale.toAffineProEt S : S.AffineEtale ⥤ S.AffineProEt` is a pro-functor.
- `AffineProEt.minimalPrecoverage S` is relatively presentable by affine étale covers.
- For any étale sheaf `F`, the pullback `ν^* F` agrees with `lan F` on `S.AffineProEt`,
  and the pullback functor `ν^* : Sh(S_ét, Ab) ⥤ Sh(S_proét, Ab)` is fully faithful.
-/

universe u

open CategoryTheory MorphismProperty Limits

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The inclusion of the affine étale site into the affine pro-étale site. -/
@[simps! obj_left map_left obj_hom]
noncomputable def AffineEtale.toAffineProEt (S : Scheme.{u}) :
    S.AffineEtale ⥤ S.AffineProEt :=
  AffinePro.toAffinePro @Etale S

@[reassoc (attr := simp)]
lemma AffineEtale.SpecMap_hom {X Y : S.AffineEtale} (f : X ⟶ Y) :
    Spec.map f.left.unop ≫ Y.hom = X.hom := by
  simpa using CommaMorphism.w f.toCommaMorphism

variable {S} in
def AffineEtale.ring (X : S.AffineEtale) : CommRingCat :=
  X.left.unop

variable {S} in
def AffineEtale.Hom.ring {X Y : S.AffineEtale} (f : X ⟶ Y) :
    Y.ring ⟶ X.ring :=
  (CommaMorphism.left f.toCommaMorphism).unop

@[simp]
lemma AffineEtale.Hom.ring_comp {X Y Z : S.AffineEtale} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    Hom.ring (f ≫ g) = Hom.ring g ≫ Hom.ring f :=
  rfl

variable {S} in
noncomputable
def AffineEtale.homMk {X Y : S.AffineEtale} (f : Y.ring ⟶ X.ring)
    (h : Scheme.Spec.map f.op ≫ Y.hom = X.hom := by cat_disch) :
    X ⟶ Y :=
  MorphismProperty.CostructuredArrow.homMk f.op trivial h

@[simp]
lemma AffineEtale.homMk_left {X Y : S.AffineEtale} (f : Y.ring ⟶ X.ring)
    (h : Scheme.Spec.map f.op ≫ Y.hom = X.hom := by cat_disch) :
    Hom.ring (homMk f h) = f :=
  rfl

@[ext]
lemma AffineEtale.Hom.ext {X Y : S.AffineEtale} {f g : X ⟶ Y}
    (h : Hom.ring f = Hom.ring g) :
    f = g := by
  apply MorphismProperty.Comma.Hom.ext
  · apply Quiver.Hom.unop_inj
    exact h
  · simp

namespace AffineProEt

lemma exists_relativeLimitPresentation (X : S.AffineProEt) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J),
      Nonempty (RelativeLimitPresentation J (AffineEtale.toAffineProEt S) X) :=
  AffinePro.exists_relativeLimitPresentation X

noncomputable
abbrev toScheme : AffineProEt S ⥤ Scheme.{u} :=
  AffinePro.toScheme @Etale S

variable {S} in
/-- The composition `S.AffineProEt ⥤ Scheme` preserves cofiltered limits. -/
noncomputable def isLimitMapConeToSchemeOfIsLimit {J : Type u} [SmallCategory J] [IsCofiltered J]
    {D : J ⥤ S.AffineProEt} (c : Cone D) (hc : IsLimit c) :
    IsLimit ((toScheme S).mapCone c) :=
  AffinePro.isLimitMapConeToSchemeOfIsLimit @Etale S (fun _ hf ↦ hf.finitePresentation) c hc

instance : PreservesCofilteredLimitsOfSize.{u, u} (toScheme S) :=
  AffinePro.preservesCofilteredLimitsOfSize_toScheme @Etale S (fun _ hf ↦ hf.finitePresentation)

private instance : PreservesCofilteredLimitsOfSize.{u, u} (AffinePro.toScheme @Etale S) :=
  AffinePro.preservesCofilteredLimitsOfSize_toScheme @Etale S (fun _ hf ↦ hf.finitePresentation)

instance : PreservesCofilteredLimitsOfSize.{u, u} (toProEt S) :=
  AffinePro.preservesCofilteredLimitsOfSize_changeProp @Etale S proAffineEtale_le_weaklyEtale

instance {X : S.AffineEtale} : Etale ((AffineEtale.toAffineProEt S).obj X).hom :=
  X.prop

instance {X : S.AffineEtale} : Etale X.hom :=
  X.prop

lemma exists_relativeLimitPresentation_hom {X Y : S.AffineProEt} (f : X ⟶ Y) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
      (pX : RelativeLimitPresentation J (AffineEtale.toAffineProEt S) X)
      (pY : RelativeLimitPresentation J (AffineEtale.toAffineProEt S) Y)
      (hom : pX.Hom pY),
      f = hom.map :=
  AffinePro.exists_relativeLimitPresentation_hom @Etale S (fun _ _ _ _ ↦ inferInstance) f

instance : Functor.IsPro.{u} (AffineEtale.toAffineProEt S) :=
  AffinePro.isPro_toAffinePro @Etale S (fun _ _ _ _ ↦ inferInstance)

instance : PreservesLimitsOfShape WalkingCospan (AffineEtale.Spec S) :=
  inferInstanceAs <| PreservesLimitsOfShape WalkingCospan
    (MorphismProperty.CostructuredArrow.toOver @Etale Scheme.Spec S)

instance : PreservesLimitsOfShape WalkingCospan (AffineEtale.toAffineProEt S) :=
  AffinePro.preservesLimitsOfShape_walkingCospan_toAffinePro @Etale S

lemma singleton_inf_le_relativelyPresentable :
    (Precoverage.singleton S.AffineProEt ⊓
      MorphismProperty.precoverage fun _ _ f ↦ Surjective f.left) ≤
      Precoverage.relativelyPresentable.{u}
        (AffineEtale.toAffineProEt S) (AffineEtale.topology S) :=
  AffinePro.singleton_inf_le_relativelyPresentable @Etale S
    (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ _ ↦ inferInstance)

/-- The coverings in the minimal precoverage on the affine pro-étale site can be written
as cofiltered limits of coverings in the affine étale site. -/
lemma minimalPrecoverage_le_relativelyPresentable :
    AffineProEt.minimalPrecoverage S ≤
      Precoverage.relativelyPresentable.{u}
        (AffineEtale.toAffineProEt S) (AffineEtale.topology S) :=
  AffinePro.minimalPrecoverage_le_relativelyPresentable @Etale S
    (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ _ ↦ inferInstance)

end AffineProEt

section SheafComparison

noncomputable
def AffineEtale.toAffineProEtCompToProEtIso :
    AffineEtale.toAffineProEt S ⋙ AffineProEt.toProEt S ≅
      AffineEtale.Spec S ⋙ toProEtale S :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)

variable {S} in
/-- Since `ProEt.forget S` is fully faithful, mapping into `(ProEt.forget S).obj V` is
naturally isomorphic to mapping into `V`. -/
noncomputable def ProEt.forgetOpCompYonedaIso (V : S.ProEt) :
    (ProEt.forget S).op ⋙ yoneda.obj ((ProEt.forget S).obj V) ≅ yoneda.obj V :=
  overForgetOpCompYonedaIso @WeaklyEtale V

/-- The presheaf pullback (i.e., the left Kan extension) of a presheaf on the small étale
site to the small pro-étale site sends cofiltered limits of affine étale `S`-schemes to
colimits, when restricted to the small affine pro-étale site. -/
instance ProEt.preservesRelativeFilteredColimits_lan_toProEtale (F : S.Etaleᵒᵖ ⥤ Ab.{u + 1}) :
    Functor.PreservesRelativeFilteredColimits.{u} (AffineEtale.toAffineProEt S)
      ((AffineProEt.toProEt S).op ⋙ (toProEtale S).op.lan.obj F) :=
  AffinePro.preservesRelativeFilteredColimits_lan_changeProp @Etale S
    (W := @WeaklyEtale) (fun _ _ _ hf ↦ have := hf; inferInstance) proAffineEtale_le_weaklyEtale
    (fun _ _ _ hf ↦ have := hf; inferInstance) F

/-- If `F` is a sheaf on the small étale site, the presheaf pullback of `F`
to the small pro-étale site (i.e., the left Kan extension) is a
sheaf when restricted to the small affine pro-étale site. -/
lemma isSheaf_lan_toProEtale (F : S.Etaleᵒᵖ ⥤ Ab.{u + 1})
    (hF : Presheaf.IsSheaf (smallEtaleTopology S) F) :
    Presheaf.IsSheaf (AffineProEt.topology S)
      ((AffineProEt.toProEt S).op ⋙ (toProEtale S).op.lan.obj F) :=
  ProSite.isSheaf_lan_comp.{u} (AffineEtale.toAffineProEt S) (AffineEtale.Spec S)
    (AffineProEt.toProEt S) (toProEtale S) (AffineEtale.toAffineProEtCompToProEtIso S)
    (AffineEtale.topology S) (AffineProEt.topology S) (smallEtaleTopology S)
    (AffineProEt.minimalPrecoverage S) (AffineProEt.generates_minimalPrecoverage S)
    (AffineProEt.minimalPrecoverage_le_relativelyPresentable S)
    (AffineProEt.minimalPrecoverage_le_finite S) F hF

namespace ProEt

/-- The pullback of an étale sheaf `F` to the pro-étale site is isomorphic to the presheaf-pullback
of `F` (i.e., left Kan extension) after restricting to the affine pro-étale site. -/
noncomputable def sheafPullbackCompIso :
    ProEt.sheafPullback S Ab.{u + 1} ⋙
      Functor.sheafPushforwardContinuous (AffineProEt.toProEt S) _ (AffineProEt.topology S) _ ⋙
      sheafToPresheaf _ _ ≅
    sheafToPresheaf _ _ ⋙ (toProEtale S).op.lan ⋙
      (Functor.whiskeringLeft _ _ _).obj (AffineProEt.toProEt S).op :=
  ProSite.sheafPullbackCompIso (AffineProEt.toProEt S) (toProEtale S)
    (AffineProEt.topology S) (smallEtaleTopology S) (ProEt.topology S)
    (fun F ↦ isSheaf_lan_toProEtale S F.obj F.property)

lemma sheafPullbackCompIso_inv_app (F : Sheaf S.smallEtaleTopology Ab.{u + 1}) :
    dsimp% (sheafPullbackCompIso S).inv.app F =
      Functor.whiskerLeft (AffineProEt.toProEt S).op
        (toSheafify (ProEt.topology S) (S.toProEtale.op.lan.obj F.obj)) ≫
      Functor.whiskerLeft (AffineProEt.toProEt S).op
        ((Functor.sheafPullbackIso _ _ _ _).inv.app _).hom :=
  ProSite.sheafPullbackCompIso_inv_app (AffineProEt.toProEt S) (toProEtale S)
    (AffineProEt.topology S) (smallEtaleTopology S) (ProEt.topology S)
    (fun F ↦ isSheaf_lan_toProEtale S F.obj F.property) F

instance isIso_unit_sheafAdjunction : IsIso (sheafAdjunction S Ab.{u + 1}).unit :=
  ProSite.isIso_unit_sheafAdjunction (AffineEtale.toAffineProEt S) (AffineEtale.Spec S)
    (AffineProEt.toProEt S) (toProEtale S) (AffineEtale.toAffineProEtCompToProEtIso S)
    (AffineEtale.topology S) (AffineProEt.topology S) (smallEtaleTopology S) (ProEt.topology S)
    (fun F ↦ isSheaf_lan_toProEtale S F.obj F.property)

instance faithful_sheafPullback : (sheafPullback S Ab.{u + 1}).Faithful :=
  ProSite.faithful_sheafPullback (AffineEtale.toAffineProEt S) (AffineEtale.Spec S)
    (AffineProEt.toProEt S) (toProEtale S) (AffineEtale.toAffineProEtCompToProEtIso S)
    (AffineEtale.topology S) (AffineProEt.topology S) (smallEtaleTopology S) (ProEt.topology S)
    (fun F ↦ isSheaf_lan_toProEtale S F.obj F.property)

instance full_sheafPullback : (sheafPullback S Ab.{u + 1}).Full :=
  ProSite.full_sheafPullback (AffineEtale.toAffineProEt S) (AffineEtale.Spec S)
    (AffineProEt.toProEt S) (toProEtale S) (AffineEtale.toAffineProEtCompToProEtIso S)
    (AffineEtale.topology S) (AffineProEt.topology S) (smallEtaleTopology S) (ProEt.topology S)
    (fun F ↦ isSheaf_lan_toProEtale S F.obj F.property)

end ProEt

end SheafComparison

end AlgebraicGeometry.Scheme
