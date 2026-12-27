/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Filtered.Connected
import Proetale.Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Proetale.Mathlib.CategoryTheory.Comma.ArrowRefinement
import Proetale.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Proetale.Mathlib.CategoryTheory.Sites.Sheafification
import Proetale.Pro.Generating
import Proetale.Pro.PresheafColimit
import Proetale.Topology.Comparison.AffineProEt

/-!
# Relative limit presentations and sheaf comparison on the affine pro-étale site

In this file we construct the inclusion
`AffineEtale.toAffineProEt S : S.AffineEtale ⥤ S.AffineProEt`,
show that the minimal precoverage on `S.AffineProEt` is relatively presentable by affine étale
covers, and deduce that the pullback functor `ν^* : Sh(S_ét, Ab) ⥤ Sh(S_proét, Ab)` is fully
faithful.
-/

universe u

open CategoryTheory MorphismProperty Limits

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The inclusion of the affine étale site into the affine pro-étale site. -/
@[simps! obj_left map_left obj_hom]
noncomputable def AffineEtale.toAffineProEt (S : Scheme.{u}) :
    S.AffineEtale ⥤ S.AffineProEt :=
  MorphismProperty.CostructuredArrow.pre Scheme.Spec (𝟭 _) S
    (by
      intro X Y f ⟨hf, hf'⟩
      rw [ofObjectProperty_top_right_iff, Functor.comp_id, essImage_Spec] at hf'
      exact .of_isAffine f)
    (by simp)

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

instance : ReflectsCofilteredLimitsOfSize.{u, u} (CategoryTheory.Over.forget S) where
  reflects_cofiltered_limits J _ _ := by
    have : IsConnected J := IsCofiltered.isConnected _
    infer_instance

instance : PreservesCofilteredLimitsOfSize.{u, u} (CategoryTheory.Over.forget S) where
  preserves_cofiltered_limits J _ _ := by
    have : IsConnected J := IsCofiltered.isConnected _
    infer_instance

-- TODO: Consider if we should make this the definition of `AffineProEt`
lemma exists_relativeLimitPresentation (X : S.AffineProEt) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J),
      Nonempty (RelativeLimitPresentation J (AffineEtale.toAffineProEt S) X) := by
  obtain ⟨J, _, _, D, t, s, hs, hts⟩ := X.prop
  have (j : J) : IsAffine (D.obj j) := (hts j).left.right.left
  have (j : J) : Etale (t.app j) := (hts j).left.left
  refine ⟨J, inferInstance, inferInstance, ⟨⟨?_, ?_, ?_⟩⟩⟩
  · refine
      { obj j := AffineEtale.mk ((Scheme.isoSpec _).inv ≫ t.app j)
        map {i j} u := by
          refine MorphismProperty.CostructuredArrow.homMk (.op (D.map u).appTop) trivial ?_
          have : D.map u ≫ t.app j = t.app i := by simp
          simp only [Functor.const_obj_obj, Spec_obj, Spec_map,
            Quiver.Hom.unop_op, AffineEtale.mk_hom]
          rw [Scheme.isoSpec_inv_naturality_assoc, this] }
  · refine { app := ?_, naturality := ?_ }
    · intro j
      dsimp
      dsimp at s
      refine MorphismProperty.Over.homMk (s.app j ≫ (Scheme.isoSpec _).hom) ?_ trivial
      cat_disch
    · intro i j u
      dsimp [Scheme.AffineProEt]
      ext
      simp [Scheme.isoSpec_hom_naturality, ← s.naturality_assoc]
  · refine isLimitOfReflects (toProEt S ⋙ ProEt.forget _ ⋙ Over.forget _) ?_
    refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ hs
    · refine NatIso.ofComponents (fun j ↦ Scheme.isoSpec _) ?_
      simp [Scheme.isoSpec_hom_naturality]
    · refine Cone.ext (Iso.refl _) (by cat_disch)

noncomputable
abbrev toScheme : AffineProEt S ⥤ Scheme.{u} :=
  toProEt S ⋙ ProEt.forget _ ⋙ Over.forget _

variable {S} in
/-- The composition `S.AffineProEt ⥤ Scheme` of the inclusion into the pro-étale site with
the forgetful functors preserves cofiltered limits: the candidate limit is the `Spec` of the
filtered colimit of global sections, which is pro-affine-étale over `S` since each transition
map is ind-étale on global sections. -/
noncomputable def isLimitMapConeToSchemeOfIsLimit {J : Type u} [SmallCategory J] [IsCofiltered J]
    {D : J ⥤ S.AffineProEt} (c : Cone D) (hc : IsLimit c) :
    IsLimit ((toScheme S).mapCone c) := by
  -- The diagram of (affine) schemes underlying `D`.
  let Dl : J ⥤ Scheme.{u} := D ⋙ toScheme S
  have hAff (j : J) : IsAffine (Dl.obj j) := inferInstanceAs (IsAffine (D.obj j).left)
  -- The corresponding diagram of rings of global sections.
  let Φ : J ⥤ CommRingCat.{u}ᵒᵖ := Dl ⋙ Scheme.Γ.rightOp
  -- A limit cone of `Dl` in `Scheme`, given by `Spec` of the (co)limit of `Φ`.
  let e : Dl ≅ Φ ⋙ Scheme.Spec :=
    NatIso.ofComponents (fun j ↦ (Dl.obj j).isoSpec)
      (fun {i j} u ↦ (Scheme.isoSpec_hom_naturality (Dl.map u)).symm)
  let cL : Cone Dl := (Cone.postcompose e.inv).obj (Scheme.Spec.mapCone (limit.cone Φ))
  have hL : IsLimit cL := (IsLimit.postcomposeInvEquiv e _).symm
    (isLimitOfPreserves Scheme.Spec (limit.isLimit Φ))
  have hne : Nonempty J := IsCofiltered.nonempty
  let j₀ : J := hne.some
  -- The ring of global sections of the limit is the filtered colimit of the global
  -- sections over the objects mapping to `j₀`.
  have hcK : IsLimit ((limit.cone Φ).whisker (Over.forget j₀)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget j₀) (limit.cone Φ)).symm
      (limit.isLimit Φ)
  have hcolim : IsColimit (coconeLeftOpOfCone ((limit.cone Φ).whisker (Over.forget j₀))) :=
    isColimitCoconeLeftOpOfCone _ hcK
  -- The transition maps out of `j₀`, as a natural transformation of ring diagrams.
  let t : (Functor.const (Over j₀)ᵒᵖ).obj ((Φ.obj j₀).unop) ⟶
      (Over.forget j₀ ⋙ Φ).leftOp :=
    { app k := (Φ.map k.unop.hom).unop
      naturality {k k'} u := by
        dsimp
        rw [Category.id_comp, ← unop_comp, ← Φ.map_comp, Over.w u.unop] }
  -- The projection to `Dl.obj j₀` is ind-étale on global sections.
  have hπ₀ : (limit.π Φ j₀).unop.hom.IndEtale := by
    refine RingHom.IndEtale.of_isColimit _ (Over j₀)ᵒᵖ _ (t := t) hcolim fun k ↦ ⟨?_, ?_⟩
    · exact indEtale_appTop_of_proAffineEtale (proAffineEtale_hom (D.map k.unop.hom))
    · dsimp [t]
      rw [← unop_comp, limit.w]
  -- Hence the projection to `Dl.obj j₀` is pro-affine-étale.
  have hπ : proAffineEtale (cL.π.app j₀) := by
    have heq : cL.π.app j₀ = Spec.map ((limit.π Φ j₀).unop) ≫ (Dl.obj j₀).isoSpec.inv := rfl
    rw [heq, proAffineEtale.cancel_right_of_respectsIso, proAffineEtale_Spec_iff]
    exact hπ₀
  -- The structure morphism to `S` is independent of the choice of `j₀`.
  have hw (j : J) : cL.π.app j ≫ (D.obj j).hom = cL.π.app j₀ ≫ (D.obj j₀).hom := by
    obtain ⟨k, f₁, f₂, -⟩ := IsCofilteredOrEmpty.cone_objs j j₀
    have h₁ : cL.π.app k ≫ Dl.map f₁ = cL.π.app j := cL.w f₁
    have h₂ : cL.π.app k ≫ Dl.map f₂ = cL.π.app j₀ := cL.w f₂
    have w₁ : Dl.map f₁ ≫ (D.obj j).hom = (D.obj k).hom := MorphismProperty.Over.w (D.map f₁)
    have w₂ : Dl.map f₂ ≫ (D.obj j₀).hom = (D.obj k).hom := MorphismProperty.Over.w (D.map f₂)
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, w₁, w₂]
  -- Assemble the limit cone in the affine pro-étale site.
  have hℓ : proAffineEtale (cL.π.app j₀ ≫ (D.obj j₀).hom) :=
    proAffineEtale.comp_mem _ _ hπ (D.obj j₀).prop
  let cA : Cone D :=
    { pt := AffineProEt.mk (cL.π.app j₀ ≫ (D.obj j₀).hom) hℓ
      π :=
        { app j := MorphismProperty.Over.homMk (cL.π.app j) (hw j)
          naturality {i j} u := by
            refine MorphismProperty.Over.Hom.ext ?_
            dsimp
            rw [Category.id_comp]
            exact (cL.w u).symm } }
  have hmapA : IsLimit ((toScheme S).mapCone cA) :=
    hL.ofIsoLimit (Cone.ext (Iso.refl _) (fun j ↦ (Category.id_comp _).symm))
  have hcA : IsLimit cA := isLimitOfReflects (toScheme S) hmapA
  exact hmapA.ofIsoLimit ((Cone.functoriality D (toScheme S)).mapIso (hcA.uniqueUpToIso hc))

instance : PreservesCofilteredLimitsOfSize.{u, u} (toScheme S) where
  preserves_cofiltered_limits _ _ _ :=
    { preservesLimit :=
        { preserves := fun {c} hc ↦ ⟨isLimitMapConeToSchemeOfIsLimit c hc⟩ } }

instance : PreservesCofilteredLimitsOfSize.{u, u} (toProEt S) where
  preserves_cofiltered_limits _ _ _ :=
    { preservesLimit :=
        { preserves := fun {c} hc ↦
            ⟨isLimitOfReflects (ProEt.forget S ⋙ CategoryTheory.Over.forget S)
              ((isLimitMapConeToSchemeOfIsLimit c hc).ofIsoLimit
                (Functor.mapConeMapCone c).symm)⟩ } }

instance {X : S.AffineEtale} : Etale ((AffineEtale.toAffineProEt S).obj X).hom :=
  X.prop

instance {X : S.AffineEtale} : Etale X.hom :=
  X.prop

set_option backward.isDefEq.respectTransparency false in
lemma exists_relativeLimitPresentation_hom {X Y : S.AffineProEt} (f : X ⟶ Y) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
      (pX : RelativeLimitPresentation J (AffineEtale.toAffineProEt S) X)
      (pY : RelativeLimitPresentation J (AffineEtale.toAffineProEt S) Y)
      (hom : pX.Hom pY),
      f = hom.map := by
  obtain ⟨J₁, _, _, ⟨pres₁⟩⟩ := Y.exists_relativeLimitPresentation
  obtain ⟨J₂, _, _, ⟨pres₂⟩⟩ := X.exists_relativeLimitPresentation
  have : ∀ (i : J₂),
      CompactSpace ↥(((pres₂.diag ⋙ AffineEtale.toAffineProEt S) ⋙ toScheme S).obj i) := by
    dsimp [toScheme, ProEt.forget, toProEt, AffineEtale.toAffineProEt]; infer_instance
  have : ∀ {i j : J₂} (f : i ⟶ j),
      IsAffineHom (((pres₂.diag ⋙ AffineEtale.toAffineProEt S) ⋙ toScheme S).map f) := fun f ↦ by
    change IsAffineHom (Spec.map (pres₂.diag.map f).left.unop)
    infer_instance
  have (i : J₂) : QuasiSeparatedSpace
      ↥(((pres₂.diag ⋙ AffineEtale.toAffineProEt S) ⋙ toScheme S).obj i) := by
    dsimp [toScheme, ProEt.forget, toProEt, AffineEtale.toAffineProEt]; infer_instance
  let t₂ : (pres₂.diag ⋙ AffineEtale.toAffineProEt S) ⋙ toScheme S ⟶ (Functor.const J₂).obj S :=
    { app := fun _ ↦ Over.hom _
      naturality := fun _ _ u ↦ by
        dsimp [toScheme, ProEt.forget, toProEt, AffineEtale.toAffineProEt]
        rw [Category.comp_id]
        exact (pres₂.diag.map u).w }
  have (i : J₂) : LocallyOfFinitePresentation (t₂.app i) := by
    change LocallyOfFinitePresentation (pres₂.diag.obj i).hom
    infer_instance
  let t₁ : (pres₁.diag ⋙ AffineEtale.toAffineProEt S) ⋙ toScheme S ⟶ (Functor.const J₁).obj S :=
    { app := fun _ ↦ Over.hom _
      naturality := fun _ _ u ↦ by
        dsimp [toScheme, ProEt.forget, toProEt, AffineEtale.toAffineProEt]
        rw [Category.comp_id]
        exact (pres₁.diag.map u).w }
  have w (i : J₂) (i' : J₁) :
      (pres₂.π.app i).left ≫ t₂.app i =
        f.left ≫ (pres₁.π.app i').left ≫ t₁.app i' := by
    dsimp only [Functor.const_obj_obj, Functor.comp_obj, t₁, t₂, toScheme, ProEt.forget,
      toProEt, AffineEtale.toAffineProEt]
    have h2 : (pres₂.π.app i).left ≫ ((AffineEtale.toAffineProEt S).obj (pres₂.diag.obj i)).hom =
        X.hom := MorphismProperty.Over.w (pres₂.π.app i)
    have h1 : (pres₁.π.app i').left ≫ ((AffineEtale.toAffineProEt S).obj (pres₁.diag.obj i')).hom =
        Y.hom := MorphismProperty.Over.w (pres₁.π.app i')
    have hf : f.left ≫ Y.hom = X.hom := MorphismProperty.Over.w f
    exact h2.trans (hf.symm.trans (congrArg (f.left ≫ ·) h1.symm))
  have (i : J₁) : LocallyOfFinitePresentation (t₁.app i) := by
    change LocallyOfFinitePresentation (pres₁.diag.obj i).hom
    infer_instance
  obtain ⟨J, _, _, G, G', _, _, g, hg, hfac⟩ := exists_eq_isLimitMap_whisker (S := S) _
    t₂ _ (isLimitOfPreserves (toScheme S) pres₂.isLimit) _ t₁ _
    (isLimitOfPreserves (toScheme S) pres₁.isLimit) f.left w
  refine ⟨J, inferInstance, inferInstance, pres₂.precomp G, pres₁.precomp G', ?_, ?_⟩
  · refine { natTrans.app := ?_, natTrans.naturality := ?_ }
    · intro j
      refine AffineEtale.homMk (Spec.preimage (g.app j)) ?_
      exact (congrArg (· ≫ (pres₁.diag.obj (G'.obj j)).hom) (Spec.map_preimage (g.app j))).trans
        (hfac j)
    · intro i j u
      ext : 1
      simp only [AffineEtale.Hom.ring_comp, AffineEtale.homMk_left]
      apply Spec.map_injective
      simp only [Spec.map_comp, Spec.map_preimage]
      exact g.naturality u
  · apply (pres₁.precomp G').isLimit.hom_ext
    intro j
    rw [RelativeLimitPresentation.Hom.map_π]
    simp only [Functor.comp_obj,
      RelativeLimitPresentation.precomp_π, Functor.whiskeringLeft_obj_obj, NatTrans.comp_app,
      Functor.const_obj_obj, Functor.constCompWhiskeringLeftIso_inv_app_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.comp_id, Category.id_comp]
    apply (toScheme S).map_injective
    dsimp
    have := hg =≫ (Cone.whisker G' ((toScheme S).mapCone { pt := Y, π := pres₁.π })).π.app j
    rw [IsLimit.map_π] at this
    change f.left ≫ _ = _ ≫ _
    simpa [AffineEtale.homMk] using this

instance : PreservesLimitsOfShape WalkingCospan (AffineEtale.Spec S) :=
  inferInstanceAs <| PreservesLimitsOfShape WalkingCospan
    (MorphismProperty.CostructuredArrow.toOver @Etale Scheme.Spec S)

instance : PreservesLimitsOfShape WalkingCospan (AffineEtale.toAffineProEt S) :=
  have : PreservesLimitsOfShape WalkingCospan (AffineEtale.toAffineProEt S ⋙ toScheme S) :=
    inferInstanceAs <| PreservesLimitsOfShape WalkingCospan
      (AffineEtale.Spec S ⋙ Etale.forget S ⋙ CategoryTheory.Over.forget S)
  preservesLimitsOfShape_of_reflects_of_preserves _ (toScheme S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
-- The arrow-refinement construction elaborates many large pullback presentations.
lemma singleton_inf_le_relativelyPresentable :
    (Precoverage.singleton S.AffineProEt ⊓
      MorphismProperty.precoverage fun _ _ f ↦ Surjective f.left) ≤
      Precoverage.relativelyPresentable.{u}
        (AffineEtale.toAffineProEt S) (AffineEtale.topology S) := by
  rintro X R ⟨⟨Y, f, rfl⟩, hf⟩
  obtain ⟨J, _, _, pY, pX, hom, rfl⟩ := exists_relativeLimitPresentation_hom _ f
  simp only [MorphismProperty.singleton_mem_precoverage_iff] at hf
  -- Scheme-level diagrams, limit cones and the level-wise comparison map.
  let GX : J ⥤ Scheme.{u} := (pX.diag ⋙ AffineEtale.toAffineProEt S) ⋙ toScheme S
  let GY : J ⥤ Scheme.{u} := (pY.diag ⋙ AffineEtale.toAffineProEt S) ⋙ toScheme S
  have hcX : IsLimit ((toScheme S).mapCone pX.cone) :=
    isLimitMapConeToSchemeOfIsLimit pX.cone pX.isLimit
  let g : GY ⟶ GX :=
    Functor.whiskerRight (Functor.whiskerRight hom.natTrans (AffineEtale.toAffineProEt S))
      (toScheme S)
  -- The level-wise comparison maps are étale, hence open.
  have hetale (k : J) : Etale (g.app k) := by
    have h1 : Etale ((AffineEtale.toAffineProEt S).map (hom.natTrans.app k)).left := by
      refine MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _
        ((AffineEtale.toAffineProEt S).obj (pX.diag.obj k)).hom ?_ ?_
      · have h2 : Etale (pX.diag.obj k).hom := (pX.diag.obj k).prop
        simpa using h2
      · rw [MorphismProperty.Over.w
          ((AffineEtale.toAffineProEt S).map (hom.natTrans.app k))]
        have h2 : Etale (pY.diag.obj k).hom := (pY.diag.obj k).prop
        simpa using h2
    exact h1
  have hopen (k : J) : IsOpenMap (g.app k).base := by
    have := hetale k
    exact isOpenMap_of_generalizingMap _ (Flat.generalizingMap _)
  -- Identify the limit of the comparison maps with `hom.map.left`.
  have heq : IsLimit.map ((toScheme S).mapCone pY.cone) hcX g = (toScheme S).map hom.map := by
    apply hcX.hom_ext
    intro k
    rw [IsLimit.map_π]
    have h2 := congrArg (toScheme S).map (hom.map_π k)
    simp only [Functor.map_comp] at h2
    exact h2.symm
  have hsurjlim : Surjective (IsLimit.map ((toScheme S).mapCone pY.cone) hcX g) := by
    rw [heq]
    exact hf
  -- Instances for the spreading lemma.
  have haff (i : J) : IsAffine (GX.obj i) :=
    inferInstanceAs (IsAffine ((AffineEtale.toAffineProEt S).obj (pX.diag.obj i)).left)
  have (i : J) : CompactSpace (GX.obj i) := by
    have : IsAffine (GX.obj i) := haff i
    infer_instance
  -- The arrow property: the image of the transition map is contained in the image of the
  -- level-wise comparison map.
  let Φ : ObjectProperty (Arrow J) := fun u ↦
    Set.range (GX.map u.hom).base ⊆ Set.range (g.app u.right).base
  have hpre : ∀ {l' l k : J} (a : l' ⟶ l) (u : l ⟶ k),
      Φ (Arrow.mk u) → Φ (Arrow.mk (a ≫ u)) := by
    intro l' l k a u hu
    rintro x ⟨y, rfl⟩
    refine hu ⟨(GX.map a) y, ?_⟩
    calc (GX.map u) ((GX.map a) y)
        = (GX.map a ≫ GX.map u) y := (Scheme.Hom.comp_apply _ _ _).symm
      _ = (GX.map (a ≫ u)) y := congrArg (fun q ↦ q y) (GX.map_comp a u).symm
  have hex : ∀ k : J, ∃ (m : J) (w : m ⟶ k), Φ (Arrow.mk w) := by
    intro k
    obtain ⟨m, w, hw⟩ := exists_range_map_subset_range_app_of_surjective_isLimitMap
      GY ((toScheme S).mapCone pY.cone) GX ((toScheme S).mapCone pX.cone) hcX g k
      (hopen k).isOpen_range hsurjlim
    exact ⟨m, w, hw⟩
  -- The refinement index category.
  have hAcof : IsCofiltered Φ.FullSubcategory :=
    CategoryTheory.ArrowRefinement.isCofiltered Φ hpre hex
  have := CategoryTheory.ArrowRefinement.initial_leftFunc Φ hpre hex
  have := CategoryTheory.ArrowRefinement.initial_rightFunc Φ hpre hex
  -- Presentations over the refinement category.
  let presBase := pX.precomp (Φ.ι ⋙ Arrow.leftFunc)
  let presXc := pX.precomp (Φ.ι ⋙ Arrow.rightFunc)
  let presYc := pY.precomp (Φ.ι ⋙ Arrow.rightFunc)
  -- The transition `Hom` from `presBase` to `presXc`, with `map = 𝟙 X`.
  let pfT : presBase.Hom presXc :=
    { natTrans :=
      { app := fun u ↦ pX.diag.map u.obj.hom
        naturality := fun u v m ↦
          (pX.diag.map_comp m.hom.left v.obj.hom).symm.trans
            ((congrArg pX.diag.map (CategoryTheory.Arrow.w m.hom)).trans
              (pX.diag.map_comp u.obj.hom m.hom.right)) } }
  have hpfT : pfT.map = 𝟙 X := by
    apply presXc.isLimit.hom_ext
    intro u
    rw [RelativeLimitPresentation.Hom.map_π, Category.id_comp]
    have h2 := pX.π.naturality u.obj.hom
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      Functor.comp_map] at h2
    exact (Category.id_comp _).trans h2.symm
  -- The level-wise comparison `Hom` from `presYc` to `presXc`, with `map = hom.map`.
  let homc : presYc.Hom presXc :=
    { natTrans := Functor.whiskerLeft (Φ.ι ⋙ Arrow.rightFunc) hom.natTrans }
  have hhomc : homc.map = hom.map := by
    apply presXc.isLimit.hom_ext
    intro u
    rw [RelativeLimitPresentation.Hom.map_π]
    exact (Category.id_comp _).trans
      (((hom.map_π ((Φ.ι ⋙ Arrow.rightFunc).obj u)).symm).trans (Category.comp_id _).symm)
  -- The pullback cone exhibiting `Y` as `X ×_X Y`.
  have hP : IsPullback hom.map (𝟙 Y) (𝟙 X) hom.map :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  -- The presentation of `Y` by level-wise pullbacks.
  let presPull : RelativeLimitPresentation Φ.FullSubcategory
      (AffineEtale.toAffineProEt S) Y :=
    RelativeLimitPresentation.pullback (F := AffineEtale.toAffineProEt S)
      (𝟙 X) hom.map hP.cone hP.isLimit
      presBase presYc presXc pfT homc hpfT hhomc
  -- The covering `Hom` from `presPull` to `presBase`, with `map = hom.map`.
  let coverHom : presPull.Hom presBase :=
    { natTrans :=
      { app := fun u ↦ pullback.fst (pfT.natTrans.app u) (homc.natTrans.app u)
        naturality := fun u v m ↦ by
          dsimp [presPull]
          simp } }
  have hcover : coverHom.map = hom.map := by
    apply presBase.isLimit.hom_ext
    intro u
    rw [RelativeLimitPresentation.Hom.map_π]
    dsimp only [coverHom, presPull, RelativeLimitPresentation.pullback]
    rw [IsPullback.lift_fst]
    have h2 : hP.cone.fst = hom.map := rfl
    rw [h2]
  -- Surjectivity of the level-wise covers.
  have hsurjU (u : Φ.FullSubcategory) : Function.Surjective
      ((AffineEtale.toScheme S).map
        (pullback.fst (pfT.natTrans.app u) (homc.natTrans.app u))).base := by
    have hpb := (IsPullback.of_hasPullback (pfT.natTrans.app u)
      (homc.natTrans.app u)).map (AffineEtale.toScheme S)
    intro x
    have hx : ((AffineEtale.toScheme S).map (pfT.natTrans.app u)) x ∈
        Set.range ((AffineEtale.toScheme S).map (homc.natTrans.app u)).base := by
      have hΦ : Φ u.obj := u.property
      exact hΦ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    refine ⟨hpb.isoPullback.inv z, ?_⟩
    calc ((AffineEtale.toScheme S).map (pullback.fst _ _)) (hpb.isoPullback.inv z)
        = (hpb.isoPullback.inv ≫
            (AffineEtale.toScheme S).map (pullback.fst _ _)) z :=
          (Scheme.Hom.comp_apply _ _ _).symm
      _ = (pullback.fst ((AffineEtale.toScheme S).map (pfT.natTrans.app u))
            ((AffineEtale.toScheme S).map (homc.natTrans.app u))) z :=
          congrArg (fun q ↦ q z) hpb.isoPullback_inv_fst
      _ = x := hz1
  -- Assemble; abstract the covering morphism so that dependent matching succeeds.
  suffices h : ∀ (t : Y ⟶ X), coverHom.map = t →
      Presieve.singleton t ∈
        Precoverage.relativelyPresentable.{u} (AffineEtale.toAffineProEt S)
          (AffineEtale.topology S) X by
    exact h hom.map hcover
  intro t ht
  refine ⟨Φ.FullSubcategory, inferInstance, hAcof,
    { pres := presBase
      pres₀ := fun i ↦ match i with
        | ⟨⟨_, _⟩, .mk⟩ => presPull
      f := fun i ↦ match i with
        | ⟨⟨_, _⟩, .mk⟩ => coverHom
      hf := fun i ↦ match i with
        | ⟨⟨_, _⟩, .mk⟩ => ht }, fun u ↦ ?_⟩
  -- The level-wise covering sieve is generated by a single surjective étale morphism.
  refine (AffineEtale.topology S).superset_covering ?_
    (AffineEtale.generate_singleton_mem_topology S
      (pullback.fst (pfT.natTrans.app u) (homc.natTrans.app u)) (hsurjU u))
  rw [Sieve.generate_le_iff]
  rintro Z gz ⟨⟩
  exact ⟨_, 𝟙 _, _,
    Presieve.ofArrows.mk (⟨⟨_, t⟩, Presieve.singleton.mk⟩ :
      (Presieve.singleton t).preZeroHypercover.I₀),
    (Category.id_comp _).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The coverings in the minimal precoverage on the affine pro-étale site can be written
as cofiltered limits of coverings in the affine étale site. -/
lemma minimalPrecoverage_le_relativelyPresentable :
    AffineProEt.minimalPrecoverage S ≤
      Precoverage.relativelyPresentable.{u}
        (AffineEtale.toAffineProEt S) (AffineEtale.topology S) := by
  rw [AffineProEt.minimalPrecoverage, sup_le_iff]
  refine ⟨?_, ?_⟩
  · intro X R hR
    let 𝒰 := Precoverage.ZeroHypercover.mk R.preZeroHypercover (by simpa)
    obtain ⟨J, _, _, ⟨pres⟩⟩ := X.exists_relativeLimitPresentation
    let 𝒰' : X.left.OpenCover :=
      𝒰.map (AffineProEt.toProEt _ ⋙ ProEt.forget _ ⋙ Over.forget _) inf_le_right
    have : ∀ (i : 𝒰'.I₀), IsAffine (𝒰'.X i) := fun i ↦ (𝒰.X i).prop.isAffine
    let F' : AffineProEt S ⥤ Scheme.{u} := toProEt _ ⋙ ProEt.forget _ ⋙ Over.forget _
    let F : S.AffineEtale ⥤ Scheme.{u} := AffineEtale.Spec _ ⋙ Etale.forget _ ⋙ Over.forget _
    have : ∀ (i : J), IsAffine ((pres.diag ⋙ F).obj i) := by
      dsimp [F, Etale.forget, AffineEtale.Spec]
      infer_instance
    let x := (toScheme S).mapCone pres.cone
    have : Finite 𝒰'.I₀ := hR.left
    obtain ⟨i, A, v, hv, g, hg⟩ := 𝒰'.exists_of_isCofiltered_of_finite (pres.diag ⋙ F) x
      (isLimitOfPreserves _ pres.isLimit)
    have _ (a) : IsOpenImmersion (v a) := hv.right ⟨a⟩
    -- TODO: make this an instance
    have : Etale (pres.diag.obj i).hom := (pres.diag.obj i).prop
    let V (a : 𝒰.I₀) : S.AffineEtale :=
      AffineEtale.mk (v a ≫ (pres.diag.obj i).hom)
    let v' (a : 𝒰.I₀) : V a ⟶ pres.diag.obj i :=
      CostructuredArrow.homMk (Spec.preimage (v a)).op trivial (by simp [V])
    let g' (a : 𝒰.I₀) : 𝒰.X a ⟶ (AffineEtale.toAffineProEt S).obj (V a) := by
      refine MorphismProperty.Over.homMk (g a) ?_ trivial
      -- TODO: add API for MorphismProperty.CostructuredArrow
      have h1 : (𝒰.f a).left ≫ X.hom = (𝒰.X a).hom := MorphismProperty.Over.w (𝒰.f a)
      have h2 : (pres.π.app i).left ≫ (pres.diag.obj i).hom = X.hom :=
        MorphismProperty.Over.w (pres.π.app i)
      change g a ≫ v a ≫ (pres.diag.obj i).hom = (𝒰.X a).hom
      rw [(hg a).w_assoc]
      exact (congrArg (· ≫ (pres.diag.obj i).hom) (rfl : (𝒰'.f a) ≫ (x.π.app i) =
        (𝒰.f a).left ≫ (pres.π.app i).left)).trans
        ((Category.assoc _ _ _).trans ((congrArg ((𝒰.f a).left ≫ ·) h2).trans h1))
    let 𝒱 : Scheme.OpenCover (Spec (pres.diag.obj _).left.unop) := ⟨⟨_, _, v⟩, hv⟩
    let covpres : 𝒰.RelativeLimitPresentation (AffineEtale.toAffineProEt S) (Over i) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact pres.precomp (Over.forget i)
      · intro a
        refine pres.restrict (v' a) _ (g' a) (𝒰.f a) ?_
        refine IsPullback.of_map_of_faithful F' ?_
        have hv' : F'.map ((AffineEtale.toAffineProEt S).map (v' a)) = v a := by
          dsimp [F', toProEt, ProEt.forget, AffineEtale.toAffineProEt, v']
          exact Spec.map_preimage (v a)
        rw [hv']
        exact hg a
      · intro a
        apply RelativeLimitPresentation.restrictHom
      · simp
    refine ⟨Over i, inferInstance, inferInstance, covpres, ?_⟩
    intro a
    apply AffineEtale.zariskiTopology_le_topology
    let iso : (covpres.preZeroHypercover a).map (AffineEtale.toScheme S) ≅
        (𝒱.pullback₁ (Spec.map (pres.diag.map a.hom).left.unop)).toPreZeroHypercover := by
      refine PreZeroHypercover.isoMk (.refl _) ?_ ?_
      · intro k
        dsimp [Etale.forget, covpres, 𝒱]
        refine Scheme.Spec.mapIso ?_ ≪≫
            PreservesPullback.iso Scheme.Spec (pres.diag.map a.hom).left (v' k).left ≪≫ ?_
        · exact PreservesPullback.iso
            (MorphismProperty.CostructuredArrow.forget _ _ _ _ ⋙
              CategoryTheory.CostructuredArrow.proj _ _) _ _
        · refine pullback.congrHom rfl ?_
          simp only [Spec_obj, MorphismProperty.CostructuredArrow.homMk_left, Spec_map,
            Quiver.Hom.unop_op, Spec.map_preimage, v']
          rfl
      · intro k
        -- TODO: Improve this by defining a `AffineEtale.toRing`
        simp only [Functor.comp_obj, Over.forget_obj, Spec_obj, Spec_map, id_eq,
          Iso.trans_hom, Functor.mapIso_hom, PreservesPullback.iso_hom, pullback.congrHom_hom,
          Category.assoc, PreZeroHypercover.map_f,
          PreZeroHypercover.RelativeLimitPresentation.preZeroHypercover_f, Functor.comp_map,
          Etale.forget_map, Over.forget_map, AffineEtale.Spec_map_left, 𝒱]
        simp only [← Scheme.Spec_map]
        change Scheme.Spec.map _ ≫ pullbackComparison _ _ _ ≫
          pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) _ _ ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst, Category.comp_id, pullbackComparison_comp_fst]
        simp only [Spec_map, ← Spec.map_comp, ← unop_comp]
        congr 2
        apply pullbackComparison_comp_fst
    rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, ← PreZeroHypercover.presieve₀]
    refine Precoverage.generate_mem_toGrothendieck ?_
    simp only [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
    apply PreZeroHypercover.mem_of_iso iso.symm
    exact (𝒱.pullback₁ (Spec.map (pres.diag.map a.hom).left.unop)).mem₀
  · apply singleton_inf_le_relativelyPresentable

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
  NatIso.ofComponents
    (fun U ↦ Equiv.toIso (ProEt.forgetFullyFaithful S).homEquiv.symm)
    (fun {U U'} f ↦ by
      ext g
      apply (ProEt.forget S).map_injective
      simp [Functor.FullyFaithful.homEquiv]
      rfl)

/-- The presheaf pullback (i.e., the left Kan extension) of a presheaf on the small étale
site to the small pro-étale site sends cofiltered limits of affine étale `S`-schemes to
colimits, when restricted to the small affine pro-étale site.

The key input is `AlgebraicGeometry.Scheme.preservesColimit_yoneda`: maps out of a
cofiltered limit of quasi-compact, quasi-separated schemes into a scheme locally of finite
presentation over the base are a filtered colimit of hom sets. -/
instance ProEt.preservesRelativeFilteredColimits_lan_toProEtale (F : S.Etaleᵒᵖ ⥤ Ab.{u + 1}) :
    Functor.PreservesRelativeFilteredColimits.{u} (AffineEtale.toAffineProEt S)
      ((AffineProEt.toProEt S).op ⋙ (toProEtale S).op.lan.obj F) := by
  constructor
  intro I _ _ K c hc
  -- The limit cone in the pro-étale site.
  have hc₁ : IsLimit ((AffineProEt.toProEt S).mapCone c) := isLimitOfPreserves _ hc
  -- The limit cone in `Over S`, obtained by reflecting the `Scheme`-level limit cone
  -- along `Over.forget S`.
  have hcOver : IsLimit ((ProEt.forget S).mapCone ((AffineProEt.toProEt S).mapCone c)) :=
    isLimitOfReflects (CategoryTheory.Over.forget S)
      (((AffineProEt.isLimitMapConeToSchemeOfIsLimit c hc).ofIsoLimit
        (Functor.mapConeMapCone c).symm).ofIsoLimit (Functor.mapConeMapCone _).symm)
  -- The comparison of the two relevant diagrams in the pro-étale site.
  have e : (K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S ≅
      (K ⋙ AffineEtale.Spec S) ⋙ toProEtale S :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft K (AffineEtale.toAffineProEtCompToProEtIso S) ≪≫
      (Functor.associator _ _ _).symm
  -- Mapping into an étale `S`-scheme commutes with the cofiltered limit, by
  -- `Scheme.preservesColimit_yoneda`.
  have hpres : ∀ (X : S.Etaleᵒᵖ),
      PreservesColimit ((K ⋙ AffineEtale.Spec S).op ⋙ (toProEtale S).op)
        (coyoneda.obj (Opposite.op ((toProEtale S).op.obj X))) := by
    intro X
    have h₁ : ∀ {i j : I} (f : i ⟶ j), IsAffineHom
        ((((K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S) ⋙
          ProEt.forget S).map f).left :=
      fun f ↦ inferInstanceAs
        (IsAffineHom ((AffineEtale.toAffineProEt S).map (K.map f)).left)
    have h₂ : ∀ (i : I), CompactSpace
        ((((K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S) ⋙
          ProEt.forget S).obj i).left :=
      fun i ↦ inferInstanceAs (CompactSpace ((AffineEtale.toAffineProEt S).obj (K.obj i)).left)
    have h₃ : ∀ (i : I), QuasiSeparatedSpace
        ((((K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S) ⋙
          ProEt.forget S).obj i).left :=
      fun i ↦ inferInstanceAs
        (QuasiSeparatedSpace ((AffineEtale.toAffineProEt S).obj (K.obj i)).left)
    have h₄ : LocallyOfFinitePresentation
        ((ProEt.forget S).obj ((toProEtale S).obj X.unop)).hom :=
      inferInstanceAs (LocallyOfFinitePresentation X.unop.hom)
    have := Scheme.preservesColimit_yoneda
      (((K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S) ⋙ ProEt.forget S)
      ((ProEt.forget S).obj ((toProEtale S).obj X.unop))
    have hyon : IsColimit
        ((yoneda.obj ((ProEt.forget S).obj ((toProEtale S).obj X.unop))).mapCocone
          ((ProEt.forget S).mapCone ((AffineProEt.toProEt S).mapCone c)).op) :=
      isColimitOfPreserves _ hcOver.op
    have hy : IsColimit ((yoneda.obj ((toProEtale S).obj X.unop)).mapCocone
        ((AffineProEt.toProEt S).mapCone c).op) :=
      IsColimit.mapCoconeEquiv (ProEt.forgetOpCompYonedaIso ((toProEtale S).obj X.unop))
        (by exact hyon)
    have hco : IsColimit ((coyoneda.obj (Opposite.op ((toProEtale S).op.obj X))).mapCocone
        ((AffineProEt.toProEt S).mapCone c).op) :=
      IsColimit.mapCoconeEquiv (Coyoneda.objOpOp _).symm hy
    let : PreservesColimit ((K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S).op
        (coyoneda.obj (Opposite.op ((toProEtale S).op.obj X))) :=
      preservesColimit_of_preserves_colimit_cocone hc₁.op hco
    exact preservesColimit_of_iso_diagram _ (NatIso.op e).symm
  let : PreservesColimit ((K ⋙ AffineEtale.Spec S).op ⋙ (toProEtale S).op)
      ((toProEtale S).op.leftKanExtension F) := inferInstance
  have e' : (K ⋙ AffineEtale.Spec S).op ⋙ (toProEtale S).op ≅
      ((K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S).op := NatIso.op e
  let : PreservesColimit ((K ⋙ AffineEtale.toAffineProEt S) ⋙ AffineProEt.toProEt S).op
      ((toProEtale S).op.leftKanExtension F) :=
    preservesColimit_of_iso_diagram _ e'
  exact ⟨isColimitOfPreserves ((toProEtale S).op.leftKanExtension F) hc₁.op⟩

/-- If `F` is a sheaf on the small étale site, the presheaf pullback of `F`
to the small pro-étale site (i.e., the left Kan extension) is a
sheaf when restricted to the small affine pro-étale site. -/
lemma isSheaf_lan_toProEtale (F : S.Etaleᵒᵖ ⥤ Ab.{u + 1})
    (hF : Presheaf.IsSheaf (smallEtaleTopology S) F) :
    Presheaf.IsSheaf (AffineProEt.topology S)
      ((AffineProEt.toProEt S).op ⋙ (toProEtale S).op.lan.obj F) := by
  apply Presheaf.isSheaf_of_generates_of_isRelativelyPresentable
      (AffineEtale.toAffineProEt S) (AffineProEt.minimalPrecoverage S)
      (AffineEtale.topology S)
  · let iso : (AffineEtale.toAffineProEt S).op ⋙
        (AffineProEt.toProEt S).op ⋙ S.toProEtale.op.lan.obj F ≅
        (AffineEtale.Spec S).op ⋙ F :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.opComp _ _).symm _ ≪≫
        Functor.isoWhiskerRight (NatIso.op (AffineEtale.toAffineProEtCompToProEtIso S).symm) _ ≪≫
        Functor.isoWhiskerRight (Functor.opComp _ _) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (asIso <| ((toProEtale S).op.lanUnit.app F)).symm
    rw [Presheaf.isSheaf_of_iso_iff iso]
    exact Functor.op_comp_isSheaf_of_isSheaf _ _ _ _ hF
  · exact AffineProEt.generates_minimalPrecoverage S
  · exact AffineProEt.minimalPrecoverage_le_relativelyPresentable S
  · exact AffineProEt.minimalPrecoverage_le_finite S

namespace ProEt

open Functor in
/-- The pullback of an étale sheaf `F` to the pro-étale site is isomorphic to the presheaf-pullback
of `F` (i.e., left Kan extension) after restricting to the affine pro-étale site. -/
noncomputable def sheafPullbackCompIso :
    ProEt.sheafPullback S Ab.{u + 1} ⋙
      Functor.sheafPushforwardContinuous (AffineProEt.toProEt S) _ (AffineProEt.topology S) _ ⋙
      sheafToPresheaf _ _ ≅
    sheafToPresheaf _ _ ⋙ (toProEtale S).op.lan ⋙
      (Functor.whiskeringLeft _ _ _).obj (AffineProEt.toProEt S).op :=
  isoWhiskerRight (Functor.sheafPullbackIso _ _ _ _) _ ≪≫
    (associator _ _ _) ≪≫
    isoWhiskerLeft _ (associator _ _ _) ≪≫
    isoWhiskerLeft _ (isoWhiskerLeft _ (Functor.associator _ _ _).symm) ≪≫
    isoWhiskerLeft _ (isoWhiskerLeft _
      (isoWhiskerRight (IsDenseSubsite.sheafEquivSheafificationCompatibility _ _ _ _).symm _)) ≪≫
    isoWhiskerLeft _ (isoWhiskerLeft _ (associator _ _ _)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    presheafToSheafSheafToPresheafIso _ _ (fun F ↦ isSheaf_lan_toProEtale _ _ F.property) ≪≫
    Functor.associator _ _ _

lemma sheafPullbackCompIso_inv_app (F : Sheaf S.smallEtaleTopology Ab.{u + 1}) :
    dsimp% (sheafPullbackCompIso S).inv.app F =
      Functor.whiskerLeft (AffineProEt.toProEt S).op
        (toSheafify (ProEt.topology S) (S.toProEtale.op.lan.obj F.obj)) ≫
      Functor.whiskerLeft (AffineProEt.toProEt S).op
        ((Functor.sheafPullbackIso _ _ _ _).inv.app _).hom := by
  dsimp [sheafPullbackCompIso, presheafToSheafSheafToPresheafIso]
  simp [Functor.sheafPushforwardContinuous]

noncomputable
def sheafPullbackCompSheafPushforwardIso :
    sheafPullback S Ab.{u + 1} ⋙ sheafPushforward S Ab.{u + 1} ⋙
      Functor.sheafPushforwardContinuous (AffineEtale.Spec S) _ (AffineEtale.topology S) _ ⋙
      sheafToPresheaf _ _ ≅
    sheafToPresheaf _ _ ⋙ (toProEtale S).op.lan ⋙
      (Functor.whiskeringLeft _ _ _).obj (toProEtale S).op ⋙
      (Functor.whiskeringLeft _ _ _).obj (AffineEtale.Spec S).op :=
  let e : ProEt.sheafPushforward S Ab.{u + 1} ⋙
        Functor.sheafPushforwardContinuous (AffineEtale.Spec S) _ (AffineEtale.topology S) _ ⋙
        sheafToPresheaf _ _ ≅
      Functor.sheafPushforwardContinuous (AffineProEt.toProEt S) _ (AffineProEt.topology S) _ ⋙
      sheafToPresheaf _ _ ⋙
      (Functor.whiskeringLeft _ _ _).obj (AffineEtale.toAffineProEt S).op :=
    Iso.refl _
  Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ sheafPullbackCompIso S) _ ≪≫
    (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    -- this is some def-eq abuse of composition and `Functor.whiskeringLeft`
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Iso.refl _))

lemma sheafPullbackCompSheafPushforwardIso_inv_app (F : Sheaf S.smallEtaleTopology Ab.{u + 1}) :
    (sheafPullbackCompSheafPushforwardIso S).inv.app F =
      Functor.whiskerLeft _ (Functor.whiskerLeft _
        (toSheafify (ProEt.topology S) (S.toProEtale.op.lan.obj F.obj))) ≫
      Functor.whiskerLeft _ (Functor.whiskerLeft _
        ((Functor.sheafPullbackIso _ _ _ _).inv.app _).hom) := by
  dsimp [sheafPullbackCompSheafPushforwardIso]
  rw [sheafPullbackCompIso_inv_app]
  rfl

instance isIso_unit_sheafAdjunction : IsIso (sheafAdjunction S Ab.{u + 1}).unit := by
  -- It suffices to check the isomorphism on the small affine étale site.
  suffices h : IsIso (Functor.whiskerRight (sheafAdjunction S Ab.{u + 1}).unit
      (Functor.sheafPushforwardContinuous (AffineEtale.Spec S) _ (AffineEtale.topology S) _ ⋙
        sheafToPresheaf _ _)) by
    rw [← Functor.whiskeringRight_obj_map] at h
    apply isIso_of_reflects_iso _
      ((Functor.whiskeringRight _ _ _).obj
      (Functor.sheafPushforwardContinuous (AffineEtale.Spec S) _ (AffineEtale.topology S) _ ⋙
        sheafToPresheaf _ _))
  let munit := Functor.whiskerRight
    (Functor.whiskerLeft (sheafToPresheaf (smallEtaleTopology S) _)
      ((toProEtale S).op.lanUnit (H := Ab.{u + 1})))
    ((Functor.whiskeringLeft _ _ _).obj (AffineEtale.Spec S).op)
  have heq :
      Functor.whiskerRight (sheafAdjunction _ Ab.{u + 1}).unit
        (Functor.sheafPushforwardContinuous (AffineEtale.Spec S) _ (AffineEtale.topology S) _ ⋙
          sheafToPresheaf _ _) =
      (Functor.leftUnitor _).hom ≫
        (Functor.sheafPushforwardContinuousCompSheafToPresheafIso _ _ _ _).hom ≫
        Functor.whiskerRight (Functor.rightUnitor _).inv _ ≫
        munit ≫
        (Functor.associator _ _ _).hom ≫
        (Functor.whiskerLeft _ (Functor.associator _ _ _).hom) ≫
        (sheafPullbackCompSheafPushforwardIso S).inv ≫
        (Functor.associator _ _ _).inv := by
    ext F U : 4
    dsimp [munit]
    simp only [Category.id_comp]
    dsimp [Functor.sheafPushforwardContinuous]
    simp only [Category.comp_id]
    rw [sheafPullbackCompSheafPushforwardIso_inv_app]
    simp only [Functor.whiskerLeft_twice, Category.assoc, Iso.hom_inv_id_assoc]
    have := Functor.lanUnit_toSheafify_sheafPullbackIso_inv_app_hom_app
      (toProEtale S) _ _ (ProEt.topology S) F (.op <| ((AffineEtale.Spec S).obj (Opposite.unop U)))
    dsimp
    simp [sheafAdjunction, Functor.lan, this]
  rw [heq]
  infer_instance

instance faithful_sheafPullback : (sheafPullback S Ab.{u + 1}).Faithful :=
  (sheafAdjunction S Ab.{u + 1}).faithful_L_of_mono_unit_app

instance full_sheafPullback : (sheafPullback S Ab.{u + 1}).Full :=
  (sheafAdjunction S Ab.{u + 1}).full_L_of_isSplitEpi_unit_app

end ProEt

end SheafComparison

end AlgebraicGeometry.Scheme
