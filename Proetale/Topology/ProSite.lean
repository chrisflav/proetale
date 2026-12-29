/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.Affine
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import Mathlib.CategoryTheory.Filtered.Connected
import Proetale.Algebra.Ind
import Proetale.Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Proetale.Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Proetale.Mathlib.AlgebraicGeometry.Sites.AffineRefinement
import Proetale.Mathlib.CategoryTheory.Comma.ArrowRefinement
import Proetale.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Proetale.Mathlib.CategoryTheory.MorphismProperty.Comma
import Proetale.Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Proetale.Mathlib.CategoryTheory.Sites.Finite
import Proetale.Mathlib.CategoryTheory.Sites.Grothendieck
import Proetale.Mathlib.CategoryTheory.Sites.MorphismProperty
import Proetale.Mathlib.CategoryTheory.Sites.Sieves
import Proetale.Morphisms.ProAffine
import Proetale.Pro.Generating
import Proetale.Pro.PresheafColimit

/-!
# General affine pro-`P` sites and site comparison for schemes

For a morphism property `P : MorphismProperty Scheme.{u}` and a base scheme `S : Scheme.{u}`,
this file develops the scheme-level theory of the small affine `P`-site
`P.CostructuredArrow ⊤ Scheme.Spec S` and the small affine pro-`P` site
`(proAffine P).Over ⊤ S`, together with the canonical inclusion
`AffinePro.toAffinePro P S : P.CostructuredArrow ⊤ Scheme.Spec S ⥤ (proAffine P).Over ⊤ S`.

Results are grouped by the exact hypotheses required, keeping everything cancellation-free
(**Regime-2-compatible**, applying e.g. to `Smooth`, `Syntomic`, and
`Flat ⊓ LocallyOfFinitePresentation`) wherever possible:

- **Cancellation-free (`Regime 2`)**: `AffinePro.toAffinePro`,
  `AffinePro.exists_relativeLimitPresentation`, `AffinePro.exists_relativeLimitPresentation_hom`,
  `AffinePro.isPro_toAffinePro`, `AffinePro.preservesCofilteredLimitsOfSize_changeProp`,
  `AffinePro.zariskiPrecoverage`, `AffinePro.zariskiTopology`, `AffinePro.minimalPrecoverage`,
  and `AffinePro.preservesRelativeFilteredColimits_lan_changeProp` (for any coefficient
  category `A`).
- **Pullback / cofiltered-limit / disjoint-union / site-generation theory**:
  `AffinePro.isLimitMapConeToSchemeOfIsLimit`, `AffinePro.exists_surjective_factorization`,
  `AffinePro.isSheafFor_ofArrows_of_finite` (general Bhatt–Scholze, Lemma 4.2.4),
  `AffinePro.exists_finite_jointly_surjective_of_mem_topology`, `AffinePro.isSheaf`,
  `AffinePro.generates_minimalPrecoverage`, `AffinePro.singleton_inf_le_relativelyPresentable`,
  and `AffinePro.minimalPrecoverage_le_relativelyPresentable`.
-/

universe u

open CategoryTheory MorphismProperty Limits

namespace AlgebraicGeometry.Scheme

section OverHelpers

variable (S : Scheme.{u})

instance : ReflectsCofilteredLimitsOfSize.{u, u} (CategoryTheory.Over.forget S) where
  reflects_cofiltered_limits J _ _ := by
    have : IsConnected J := IsCofiltered.isConnected _
    infer_instance

instance : PreservesCofilteredLimitsOfSize.{u, u} (CategoryTheory.Over.forget S) where
  preserves_cofiltered_limits J _ _ := by
    have : IsConnected J := IsCofiltered.isConnected _
    infer_instance

lemma OpenCover.exists_finite_restrictIndex_mem {X : Scheme.{u}}
    [CompactSpace X] (𝒰 : X.OpenCover) :
    ∃ (ι : Type u) (_ : Finite ι) (s : ι → 𝒰.I₀),
      (𝒰.restrictIndex s).presieve₀ ∈ Scheme.zariskiPrecoverage X :=
  ⟨𝒰.finiteSubcover.I₀, inferInstance, _, 𝒰.finiteSubcover.mem₀⟩

variable {S}

/-- Points of pullbacks in `W.Over ⊤ S` surject onto compatible pairs of points whenever the
underlying scheme square is a pullback. -/
lemma exists_left_base_preimage_of_isPullback {W : MorphismProperty Scheme.{u}}
    {P X Y Z : W.Over ⊤ S} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z}
    (hL : IsPullback fst.left snd.left f.left g.left) (x : X.left) (y : Y.left)
    (hxy : f.left.base x = g.left.base y) :
    ∃ p : P.left, fst.left.base p = x ∧ snd.left.base p = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨hL.isoPullback.inv.base z, ?_, ?_⟩
  · calc fst.left.base (hL.isoPullback.inv.base z)
        = (hL.isoPullback.inv ≫ fst.left).base z := rfl
      _ = (pullback.fst f.left g.left).base z := by rw [hL.isoPullback_inv_fst]
      _ = x := hz₁
  · calc snd.left.base (hL.isoPullback.inv.base z)
        = (hL.isoPullback.inv ≫ snd.left).base z := rfl
      _ = (pullback.snd f.left g.left).base z := by rw [hL.isoPullback_inv_snd]
      _ = y := hz₂

/-- Since `MorphismProperty.Over.forget W ⊤ S` is fully faithful, mapping into
`(MorphismProperty.Over.forget W ⊤ S).obj V` is naturally isomorphic to mapping into `V`. -/
noncomputable def overForgetOpCompYonedaIso (W : MorphismProperty Scheme.{u}) (V : W.Over ⊤ S) :
    (MorphismProperty.Over.forget W ⊤ S).op ⋙
      yoneda.obj ((MorphismProperty.Over.forget W ⊤ S).obj V) ≅ yoneda.obj V :=
  NatIso.ofComponents
    (fun U ↦ Equiv.toIso (MorphismProperty.Comma.forgetFullyFaithful _ _ _).homEquiv.symm)
    (fun {U U'} f ↦ by
      ext g
      apply (MorphismProperty.Over.forget W ⊤ S).map_injective
      simp [Functor.FullyFaithful.homEquiv]
      rfl)

end OverHelpers

/-! ### The small affine pro-`P` site `(proAffine P).Over ⊤ S` -/

namespace AffinePro

variable (P : MorphismProperty Scheme.{u}) (S : Scheme.{u})

/-- Every object of `(proAffine P).Over ⊤ S` has an affine underlying scheme. -/
instance {P : MorphismProperty Scheme.{u}} {S : Scheme.{u}} (X : (proAffine P).Over ⊤ S) :
    IsAffine X.left :=
  X.prop.isAffine

/-- Forgetful functor from `(proAffine P).Over ⊤ S` to `Scheme`. -/
noncomputable abbrev toScheme : (proAffine P).Over ⊤ S ⥤ Scheme.{u} :=
  MorphismProperty.Over.forget (proAffine P) ⊤ S ⋙ CategoryTheory.Over.forget S

/-- The canonical inclusion from the small affine `P`-site into the small affine pro-`P` site. -/
@[simps! obj_left map_left obj_hom]
noncomputable def toAffinePro :
    P.CostructuredArrow ⊤ Scheme.Spec S ⥤ (proAffine P).Over ⊤ S :=
  MorphismProperty.CostructuredArrow.pre Scheme.Spec (𝟭 _) S
    (by
      intro X Y f ⟨hf, hf'⟩
      rw [ofObjectProperty_top_right_iff, Functor.comp_id, essImage_Spec] at hf'
      exact .of_isAffine f hf)
    (by simp)

/-! #### Cancellation-free (`Regime 2`) relative limit presentations -/

variable {P S} in
/-- Every object of `(proAffine P).Over ⊤ S` admits a relative limit presentation by affine
`P`-schemes over `S` (cancellation-free). -/
lemma exists_relativeLimitPresentation [P.RespectsIso] (X : (proAffine P).Over ⊤ S) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J),
      Nonempty (RelativeLimitPresentation J (toAffinePro P S) X) := by
  obtain ⟨J, _, _, D, t, s, hs, hts⟩ := X.prop
  have (j : J) : IsAffine (D.obj j) := (hts j).left.right.left
  have hPt (j : J) : P (t.app j) := (hts j).left.left
  refine ⟨J, inferInstance, inferInstance, ⟨⟨?_, ?_, ?_⟩⟩⟩
  · refine
      { obj j := affineOverMk ((Scheme.isoSpec _).inv ≫ t.app j)
          (MorphismProperty.RespectsIso.precomp _ _ _ (hPt j))
        map {i j} u := by
          refine MorphismProperty.CostructuredArrow.homMk (.op (D.map u).appTop) trivial ?_
          have : D.map u ≫ t.app j = t.app i := by simp
          simp only [Functor.const_obj_obj, Spec_obj, Spec_map,
            Quiver.Hom.unop_op, affineOverMk_hom]
          rw [Scheme.isoSpec_inv_naturality_assoc, this] }
  · refine { app := ?_, naturality := ?_ }
    · intro j
      dsimp
      dsimp at s
      refine MorphismProperty.Over.homMk (s.app j ≫ (Scheme.isoSpec _).hom) ?_ trivial
      cat_disch
    · intro i j u
      ext
      simp [Scheme.isoSpec_hom_naturality, ← s.naturality_assoc]
  · refine isLimitOfReflects (toScheme P S) ?_
    refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ hs
    · refine NatIso.ofComponents (fun j ↦ Scheme.isoSpec _) ?_
      simp [Scheme.isoSpec_hom_naturality]
    · refine Cone.ext (Iso.refl _) (by cat_disch)

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism in `(proAffine P).Over ⊤ S` lifts to a morphism of relative limit
presentations by affine `P`-schemes over `S`, whenever `P ≤ LocallyOfFinitePresentation` and
`toScheme P S` preserves cofiltered limits (cancellation-free). -/
lemma exists_relativeLimitPresentation_hom [P.RespectsIso]
    (hLfp : P ≤ @LocallyOfFinitePresentation)
    [PreservesCofilteredLimitsOfSize.{u, u} (toScheme P S)]
    {X Y : (proAffine P).Over ⊤ S} (f : X ⟶ Y) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
      (pX : RelativeLimitPresentation J (toAffinePro P S) X)
      (pY : RelativeLimitPresentation J (toAffinePro P S) Y)
      (hom : pX.Hom pY),
      f = hom.map := by
  obtain ⟨J₁, _, _, ⟨pres₁⟩⟩ := exists_relativeLimitPresentation Y
  obtain ⟨J₂, _, _, ⟨pres₂⟩⟩ := exists_relativeLimitPresentation X
  have : ∀ (i : J₂),
      CompactSpace ↥(((pres₂.diag ⋙ toAffinePro P S) ⋙ toScheme P S).obj i) := by
    dsimp [toScheme, toAffinePro]; infer_instance
  have : ∀ {i j : J₂} (a : i ⟶ j),
      IsAffineHom (((pres₂.diag ⋙ toAffinePro P S) ⋙ toScheme P S).map a) := fun a ↦ by
    change IsAffineHom (Spec.map (pres₂.diag.map a).left.unop)
    infer_instance
  have (i : J₂) : QuasiSeparatedSpace
      ↥(((pres₂.diag ⋙ toAffinePro P S) ⋙ toScheme P S).obj i) := by
    dsimp [toScheme, toAffinePro]; infer_instance
  let t₂ : (pres₂.diag ⋙ toAffinePro P S) ⋙ toScheme P S ⟶ (Functor.const J₂).obj S :=
    { app := fun _ ↦ Over.hom _
      naturality := fun _ _ u ↦ by
        dsimp [toScheme, toAffinePro]
        rw [Category.comp_id]
        exact (pres₂.diag.map u).w }
  have (i : J₂) : LocallyOfFinitePresentation (t₂.app i) :=
    hLfp _ (pres₂.diag.obj i).prop
  let t₁ : (pres₁.diag ⋙ toAffinePro P S) ⋙ toScheme P S ⟶ (Functor.const J₁).obj S :=
    { app := fun _ ↦ Over.hom _
      naturality := fun _ _ u ↦ by
        dsimp [toScheme, toAffinePro]
        rw [Category.comp_id]
        exact (pres₁.diag.map u).w }
  have w (i : J₂) (i' : J₁) :
      (pres₂.π.app i).left ≫ t₂.app i =
        f.left ≫ (pres₁.π.app i').left ≫ t₁.app i' := by
    dsimp only [Functor.const_obj_obj, Functor.comp_obj, t₁, t₂, toScheme, toAffinePro]
    have h2 : (pres₂.π.app i).left ≫ ((toAffinePro P S).obj (pres₂.diag.obj i)).hom =
        X.hom := MorphismProperty.Over.w (pres₂.π.app i)
    have h1 : (pres₁.π.app i').left ≫ ((toAffinePro P S).obj (pres₁.diag.obj i')).hom =
        Y.hom := MorphismProperty.Over.w (pres₁.π.app i')
    have hf : f.left ≫ Y.hom = X.hom := MorphismProperty.Over.w f
    exact h2.trans (hf.symm.trans (congrArg (f.left ≫ ·) h1.symm))
  have (i : J₁) : LocallyOfFinitePresentation (t₁.app i) :=
    hLfp _ (pres₁.diag.obj i).prop
  obtain ⟨J, _, _, G, G', _, _, g, hg, hfac⟩ := exists_eq_isLimitMap_whisker (S := S) _
    t₂ _ (isLimitOfPreserves (toScheme P S) pres₂.isLimit) _ t₁ _
    (isLimitOfPreserves (toScheme P S) pres₁.isLimit) f.left w
  refine ⟨J, inferInstance, inferInstance, pres₂.precomp G, pres₁.precomp G', ?_, ?_⟩
  · refine { natTrans.app := ?_, natTrans.naturality := ?_ }
    · intro j
      refine MorphismProperty.CostructuredArrow.homMk (Spec.preimage (g.app j)).op trivial ?_
      exact (congrArg (· ≫ (pres₁.diag.obj (G'.obj j)).hom) (Spec.map_preimage (g.app j))).trans
        (hfac j)
    · intro i j u
      refine MorphismProperty.Comma.Hom.ext (Quiver.Hom.unop_inj ?_) (by simp)
      apply Spec.map_injective
      simp only [MorphismProperty.Comma.comp_left, unop_comp,
        MorphismProperty.CostructuredArrow.homMk_left, Quiver.Hom.unop_op,
        Spec.map_comp, Spec.map_preimage]
      exact g.naturality u
  · apply (pres₁.precomp G').isLimit.hom_ext
    intro j
    rw [RelativeLimitPresentation.Hom.map_π]
    simp only [Functor.comp_obj,
      RelativeLimitPresentation.precomp_π, Functor.whiskeringLeft_obj_obj, NatTrans.comp_app,
      Functor.const_obj_obj, Functor.constCompWhiskeringLeftIso_inv_app_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.comp_id, Category.id_comp]
    apply (toScheme P S).map_injective
    dsimp
    have := hg =≫ (Cone.whisker G' ((toScheme P S).mapCone { pt := Y, π := pres₁.π })).π.app j
    rw [IsLimit.map_π] at this
    change f.left ≫ _ = _ ≫ _
    simpa using this

/-- `toAffinePro P S` is a pro-functor whenever `P ≤ LocallyOfFinitePresentation` and
`toScheme P S` preserves cofiltered limits (cancellation-free). -/
lemma isPro_toAffinePro [P.RespectsIso] (hLfp : P ≤ @LocallyOfFinitePresentation)
    [PreservesCofilteredLimitsOfSize.{u, u} (toScheme P S)] :
    Functor.IsPro.{u} (toAffinePro P S) :=
  ⟨fun f ↦ exists_relativeLimitPresentation_hom P S hLfp f⟩

/-- For any `W` with `proAffine P ≤ W`, the inclusion `changeProp : (proAffine P).Over ⊤ S ⥤
W.Over ⊤ S` preserves cofiltered limits whenever `toScheme P S` does (cancellation-free). -/
lemma preservesCofilteredLimitsOfSize_changeProp {W : MorphismProperty Scheme.{u}}
    (hPW : proAffine P ≤ W) [PreservesCofilteredLimitsOfSize.{u, u} (toScheme P S)] :
    PreservesCofilteredLimitsOfSize.{u, u}
      (MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl) where
  preserves_cofiltered_limits _ _ _ :=
    { preservesLimit :=
        { preserves := fun {c} hc ↦
            ⟨isLimitOfReflects (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)
              ((isLimitOfPreserves (toScheme P S) hc).ofIsoLimit
                (Functor.mapConeMapCone c).symm)⟩ } }

/-! #### Cofiltered limits in `(proAffine P).Over ⊤ S` -/

/-- The forgetful functor `(proAffine P).Over ⊤ S ⥤ Scheme` preserves cofiltered limits
whenever `P` comes from a ring-hom property `Q ≤ FinitePresentation` and `proAffine P` is
stable under composition and cancels from the right. -/
noncomputable def isLimitMapConeToSchemeOfIsLimit
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q]
    (hQ : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S), Q f → f.FinitePresentation)
    [(proAffine P).HasOfPostcompProperty (proAffine P)]
    [(proAffine P).IsStableUnderComposition]
    {J : Type u} [SmallCategory J] [IsCofiltered J]
    {D : J ⥤ (proAffine P).Over ⊤ S} (c : Cone D) (hc : IsLimit c) :
    IsLimit ((toScheme P S).mapCone c) := by
  let Dl : J ⥤ Scheme.{u} := D ⋙ toScheme P S
  have hAff (j : J) : IsAffine (Dl.obj j) := inferInstanceAs (IsAffine (D.obj j).left)
  let Φ : J ⥤ CommRingCat.{u}ᵒᵖ := Dl ⋙ Scheme.Γ.rightOp
  let e : Dl ≅ Φ ⋙ Scheme.Spec :=
    NatIso.ofComponents (fun j ↦ (Dl.obj j).isoSpec)
      (fun {i j} u ↦ (Scheme.isoSpec_hom_naturality (Dl.map u)).symm)
  let cL : Cone Dl := (Cone.postcompose e.inv).obj (Scheme.Spec.mapCone (limit.cone Φ))
  have hL : IsLimit cL := (IsLimit.postcomposeInvEquiv e _).symm
    (isLimitOfPreserves Scheme.Spec (limit.isLimit Φ))
  have hne : Nonempty J := IsCofiltered.nonempty
  let j₀ : J := hne.some
  have hcK : IsLimit ((limit.cone Φ).whisker (Over.forget j₀)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget j₀) (limit.cone Φ)).symm
      (limit.isLimit Φ)
  have hcolim : IsColimit (coconeLeftOpOfCone ((limit.cone Φ).whisker (Over.forget j₀))) :=
    isColimitCoconeLeftOpOfCone _ hcK
  let t : (Functor.const (Over j₀)ᵒᵖ).obj ((Φ.obj j₀).unop) ⟶
      (Over.forget j₀ ⋙ Φ).leftOp :=
    { app k := (Φ.map k.unop.hom).unop
      naturality {k k'} u := by
        dsimp
        rw [Category.id_comp, ← unop_comp, ← Φ.map_comp, Over.w u.unop] }
  have hind_ind :
      MorphismProperty.ind.{u} (MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)) =
        MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) :=
    MorphismProperty.ind_ind_of_finitePresentation fun f hf ↦ hQ f.hom hf
  have hπ₀ : MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) (limit.π Φ j₀).unop := by
    rw [← hind_ind]
    refine ⟨(Over j₀)ᵒᵖ, inferInstance, inferInstance, (Over.forget j₀ ⋙ Φ).leftOp, t,
      (coconeLeftOpOfCone ((limit.cone Φ).whisker (Over.forget j₀))).ι, hcolim, fun k ↦ ⟨?_, ?_⟩⟩
    · have hpro : proAffine P (D.map k.unop.hom).left :=
        MorphismProperty.of_postcomp (W := proAffine P) (W' := proAffine P) _
          (D.obj j₀).hom (D.obj j₀).prop (by simpa using (D.obj k.unop.left).prop)
      exact (proAffine.iff_appTop P).mp hpro
    · dsimp [t]
      rw [← unop_comp, limit.w]
  have hπ : proAffine P (cL.π.app j₀) := by
    have heq : cL.π.app j₀ = Spec.map ((limit.π Φ j₀).unop) ≫ (Dl.obj j₀).isoSpec.inv := rfl
    rw [heq, MorphismProperty.cancel_right_of_respectsIso (P := proAffine P), proAffine.Spec_iff P]
    exact hπ₀
  have hw (j : J) : cL.π.app j ≫ (D.obj j).hom = cL.π.app j₀ ≫ (D.obj j₀).hom := by
    obtain ⟨k, f₁, f₂, -⟩ := IsCofilteredOrEmpty.cone_objs j j₀
    have h₁ : cL.π.app k ≫ Dl.map f₁ = cL.π.app j := cL.w f₁
    have h₂ : cL.π.app k ≫ Dl.map f₂ = cL.π.app j₀ := cL.w f₂
    have w₁ : Dl.map f₁ ≫ (D.obj j).hom = (D.obj k).hom := MorphismProperty.Over.w (D.map f₁)
    have w₂ : Dl.map f₂ ≫ (D.obj j₀).hom = (D.obj k).hom := MorphismProperty.Over.w (D.map f₂)
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, w₁, w₂]
  have hℓ : proAffine P (cL.π.app j₀ ≫ (D.obj j₀).hom) :=
    (proAffine P).comp_mem _ _ hπ (D.obj j₀).prop
  let cA : Cone D :=
    { pt := MorphismProperty.Over.mk _ (cL.π.app j₀ ≫ (D.obj j₀).hom) hℓ
      π :=
        { app j := MorphismProperty.Over.homMk (cL.π.app j) (hw j)
          naturality {i j} u := by
            refine MorphismProperty.Over.Hom.ext ?_
            dsimp
            rw [Category.id_comp]
            exact (cL.w u).symm } }
  have hmapA : IsLimit ((toScheme P S).mapCone cA) :=
    hL.ofIsoLimit (Cone.ext (Iso.refl _) (fun j ↦ (Category.id_comp _).symm))
  have hcA : IsLimit cA := isLimitOfReflects (toScheme P S) hmapA
  exact hmapA.ofIsoLimit ((Cone.functoriality D (toScheme P S)).mapIso (hcA.uniqueUpToIso hc))

lemma preservesCofilteredLimitsOfSize_toScheme
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q]
    (hQ : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S), Q f → f.FinitePresentation)
    [(proAffine P).HasOfPostcompProperty (proAffine P)]
    [(proAffine P).IsStableUnderComposition] :
    PreservesCofilteredLimitsOfSize.{u, u} (toScheme P S) where
  preserves_cofiltered_limits _ _ _ :=
    { preservesLimit :=
        { preserves := fun {c} hc ↦
            ⟨isLimitMapConeToSchemeOfIsLimit P S hQ c hc⟩ } }

/-! #### Pullbacks in `(proAffine P).Over ⊤ S` -/

@[instance_reducible]
noncomputable def createsLimitsOfShape_walkingCospan_forget
    [P.IsStableUnderBaseChange] [(proAffine P).IsStableUnderComposition]
    [(proAffine P).HasOfPostcompProperty (proAffine P)] :
    CreatesLimitsOfShape WalkingCospan (MorphismProperty.Over.forget (proAffine P) ⊤ S) := by
  apply (config := { allowSynthFailures := true })
    MorphismProperty.Comma.forgetCreatesLimitsOfShapeOfClosed
  · exact inferInstanceAs (HasLimitsOfShape WalkingCospan (Over S))
  · exact inferInstanceAs (((proAffine P).overObj (X := S)).IsClosedUnderLimitsOfShape _)

lemma hasPullbacks [P.IsStableUnderBaseChange] [(proAffine P).IsStableUnderComposition]
    [(proAffine P).HasOfPostcompProperty (proAffine P)] :
    HasPullbacks ((proAffine P).Over ⊤ S) := by
  apply (config := { allowSynthFailures := true })
    MorphismProperty.Comma.hasLimitsOfShape_of_closedUnderLimitsOfShape
  · exact inferInstanceAs (HasLimitsOfShape WalkingCospan (Over S))
  · exact inferInstanceAs (((proAffine P).overObj (X := S)).IsClosedUnderLimitsOfShape _)

lemma preservesLimitsOfShape_walkingCospan_toAffinePro
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
    [(proAffine P).IsStableUnderComposition] [(proAffine P).HasOfPostcompProperty (proAffine P)] :
    PreservesLimitsOfShape WalkingCospan (toAffinePro P S) := by
  have := createsLimitsOfShape_walkingCospan_forget P S
  have : PreservesLimitsOfShape WalkingCospan (toAffinePro P S ⋙ toScheme P S) :=
    inferInstanceAs <| PreservesLimitsOfShape WalkingCospan
      (MorphismProperty.CostructuredArrow.toOver P Scheme.Spec S ⋙
        MorphismProperty.Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (toScheme P S)

/-! #### Zariski and minimal precoverages on `(proAffine P).Over ⊤ S` (Regime 2) -/

/-- The Zariski precoverage on `(proAffine P).Over ⊤ S`. -/
noncomputable def zariskiPrecoverage : Precoverage ((proAffine P).Over ⊤ S) :=
  Precoverage.comap (toScheme P S) Scheme.zariskiPrecoverage
  deriving Precoverage.HasIsos, Precoverage.IsStableUnderComposition

lemma isStableUnderBaseChange_zariskiPrecoverage [P.IsStableUnderBaseChange]
    [(proAffine P).IsStableUnderComposition] [(proAffine P).HasOfPostcompProperty (proAffine P)] :
    (zariskiPrecoverage P S).IsStableUnderBaseChange := by
  have := createsLimitsOfShape_walkingCospan_forget P S
  have := hasPullbacks P S
  dsimp [zariskiPrecoverage]
  infer_instance

/-- The Zariski topology on `(proAffine P).Over ⊤ S`. -/
noncomputable def zariskiTopology : GrothendieckTopology ((proAffine P).Over ⊤ S) :=
  (zariskiPrecoverage P S).toGrothendieck

/-- The minimal precoverage on `(proAffine P).Over ⊤ S`, consisting of finite Zariski covers
and singleton surjective covers. -/
noncomputable def minimalPrecoverage : Precoverage ((proAffine P).Over ⊤ S) :=
  (.finite _ ⊓ zariskiPrecoverage P S) ⊔
  (.singleton _ ⊓ MorphismProperty.precoverage (fun _ _ f ↦ Surjective f.left))

lemma minimalPrecoverage_le_finite : minimalPrecoverage P S ≤ .finite _ := by
  rw [minimalPrecoverage, sup_le_iff]
  exact ⟨inf_le_left, le_trans inf_le_left (Precoverage.singleton_le_finite _)⟩

variable {P S} in
/-- A jointly surjective family of open immersions in `(proAffine P).Over ⊤ S` generates a
covering sieve for the Zariski topology. -/
lemma generate_mem_zariskiTopology {X : (proAffine P).Over ⊤ S} {ι : Type*}
    {V : ι → (proAffine P).Over ⊤ S} (g : ∀ i, V i ⟶ X)
    (hoi : ∀ i, IsOpenImmersion (g i).left)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((g i).left.base)) :
    Sieve.generate (Presieve.ofArrows V g) ∈ zariskiTopology P S X := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    Functor.comp_obj, Over.forget_obj, Functor.comp_map, Comma.forget_map, Over.forget_map,
    Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨hsurj, hoi⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a sieve on `(changeProp ...).obj X` is a covering sieve for the small Zariski topology on
`W.Over ⊤ S`, it contains for every point `x : X.left` a basic open immersion lying in
`(proAffine P).Over ⊤ S`. -/
lemma exists_basicOpen_mem_of_mem_zariskiTopology {W : MorphismProperty Scheme.{u}}
    [W.IsMultiplicative] [W.IsStableUnderBaseChange] [IsZariskiLocalAtSource W]
    [W.HasOfPostcompProperty W] [P.ContainsIdentities] [IsZariskiLocalAtSource P]
    [(proAffine P).IsStableUnderComposition]
    (hPW : proAffine P ≤ W) {X : (proAffine P).Over ⊤ S}
    {T : Sieve ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).obj X)}
    (hT : T ∈ S.smallGrothendieckTopology (P := @IsOpenImmersion) (Q := W)
      ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl).obj X)) :
    ∃ (Z : X.left → (proAffine P).Over ⊤ S) (ι : ∀ x, Z x ⟶ X),
      (∀ x, IsOpenImmersion (ι x).left) ∧ (∀ x, x ∈ Set.range (ι x).left.base) ∧
      (∀ x, T ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl).map (ι x))) := by
  have := Scheme.locallyCoverDense_of_le (P := @IsOpenImmersion) (Q := W) S
    (fun _ _ _ _ ↦ IsZariskiLocalAtSource.of_isOpenImmersion _)
  let ιW := MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hPW le_rfl
  have hTP : T.functorPushforward (MorphismProperty.Over.forget W ⊤ S) ∈
      S.overGrothendieckTopology @IsOpenImmersion X.toComma :=
    (@Functor.mem_restrictedTopology_iff (W.Over ⊤ S) _ _ _
      (MorphismProperty.Over.forget W ⊤ S)
      (S.overGrothendieckTopology @IsOpenImmersion) _ _ _ (ιW.obj X) T).mp hT
  obtain ⟨𝒰, _, hle⟩ :=
    (Scheme.mem_overGrothendieckTopology (S := S) (P := @IsOpenImmersion)
      X.toComma _).mp hTP
  have hcov : ⋃ j, Set.range (𝒰.f j).base = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, y, hy⟩ := Scheme.Cover.exists_eq 𝒰 x
    exact Set.mem_iUnion.mpr ⟨j, y, hy⟩
  obtain ⟨idx, g, e, hmem, he⟩ :=
    exists_basicOpen_lift_of_isAffine_cover 𝒰.f hcov
  let Z : X.left → (proAffine P).Over ⊤ S := fun x ↦
    MorphismProperty.Over.mk _ ((X.left.basicOpen (g x)).ι ≫ X.hom)
      ((proAffine P).comp_mem _ _
        (proAffine.of_isAffine _ (IsZariskiLocalAtSource.of_isOpenImmersion _)) X.prop)
  let ι' : ∀ x, Z x ⟶ X := fun x ↦
    MorphismProperty.Over.homMk (X.left.basicOpen (g x)).ι
  have hT_map : ∀ x : X.left, T (ιW.map (ι' x)) := by
    intro x
    obtain ⟨Z', h, k, hTh, hcomp⟩ :=
      hle ((𝒰.X (idx x)).asOver S) ((𝒰.f (idx x)).asOver S) ⟨idx x⟩
    have hk_over : k.left ≫ h.left = 𝒰.f (idx x) := by
      simpa using (congr_arg Over.Hom.left hcomp).symm
    have hZ' : Z'.hom = h.left ≫ X.hom := by
      simpa using h.toCommaMorphism.w.symm
    have h_assoc : (e x ≫ k.left) ≫ h.left = (X.left.basicOpen (g x)).ι := by
      rw [Category.assoc, hk_over, he]
    have heq : (e x ≫ k.left) ≫ Z'.hom = (Z x).hom := by
      rw [hZ', ← Category.assoc, h_assoc]
      rfl
    let f_x : ιW.obj (Z x) ⟶ Z' :=
      MorphismProperty.Over.homMk (e x ≫ k.left) heq
    have : f_x ≫ h = ιW.map (ι' x) :=
      MorphismProperty.Over.Hom.ext h_assoc
    rw [← this]
    exact T.downward_closed hTh f_x
  exact ⟨Z, ι', fun x ↦ inferInstanceAs (IsOpenImmersion (X.left.basicOpen (g x)).ι),
    fun x ↦ ⟨⟨x, hmem x⟩, rfl⟩, hT_map⟩

lemma locallyCoverDense_zariski {W : MorphismProperty Scheme.{u}}
    [W.IsMultiplicative] [W.IsStableUnderBaseChange] [IsZariskiLocalAtSource W]
    [W.HasOfPostcompProperty W] [P.ContainsIdentities] [IsZariskiLocalAtSource P]
    [(proAffine P).IsStableUnderComposition] (hPW : proAffine P ≤ W) :
    (MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).LocallyCoverDense
      (S.smallGrothendieckTopology (P := @IsOpenImmersion) (Q := W)) := by
  let ιW := MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hPW le_rfl
  refine ⟨fun {X} ⟨T, hT⟩ ↦ ?_⟩
  obtain ⟨Z, ι', hoi, hrange, hT_map⟩ :=
    exists_basicOpen_mem_of_mem_zariskiTopology P S hPW hT
  dsimp only
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
      (P := @IsOpenImmersion) (Q := W) S
      (fun _ _ _ _ ↦ IsZariskiLocalAtSource.of_isOpenImmersion _)]
  apply (Scheme.mem_toGrothendieck_smallPretopology _ _).mpr
  intro x
  obtain ⟨y, hy⟩ := hrange x
  refine ⟨ιW.obj (Z x), ιW.map (ι' x), y, ?_, hoi x, hy⟩
  exact ⟨Z x, ι' x, 𝟙 _, hT_map x, (Category.id_comp _).symm⟩

lemma restrictedTopology_zariski_eq_zariskiTopology {W : MorphismProperty Scheme.{u}}
    [W.IsMultiplicative] [W.IsStableUnderBaseChange] [IsZariskiLocalAtSource W]
    [W.HasOfPostcompProperty W] [P.ContainsIdentities] [IsZariskiLocalAtSource P]
    [(proAffine P).IsStableUnderComposition] (hPW : proAffine P ≤ W) :
    (MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).restrictedTopology
      (S.smallGrothendieckTopology (P := @IsOpenImmersion) (Q := W)) = zariskiTopology P S := by
  have := locallyCoverDense_zariski P S hPW
  let ι := MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hPW le_rfl
  refine le_antisymm (fun X T hT ↦ ?_) ?_
  · rw [Functor.mem_restrictedTopology_iff] at hT
    obtain ⟨Z, f, hoi, hrange, hTmem⟩ :=
      exists_basicOpen_mem_of_mem_zariskiTopology P S hPW hT
    have hT' : ∀ x, T (f x) := fun x ↦ by
      have h := hTmem x
      rwa [Sieve.functorPushforward_apply,
        Sieve.mem_functorPushforward_iff_of_full_of_faithful] at h
    refine GrothendieckTopology.superset_covering _
      (S := Sieve.generate (Presieve.ofArrows Z f)) ?_
      (generate_mem_zariskiTopology f hoi fun x ↦ ⟨x, hrange x⟩)
    rw [Sieve.generate_le_iff]
    rintro - - ⟨x⟩
    exact hT' x
  · rw [zariskiTopology, Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro X R hR
    obtain ⟨I, Y, f, rfl⟩ := R.exists_eq_ofArrows
    rw [GrothendieckTopology.mem_toPrecoverage_iff]
    simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      Functor.comp_obj, Over.forget_obj, Functor.comp_map, Comma.forget_map, Over.forget_map,
      Scheme.ofArrows_mem_precoverage_iff] at hR
    obtain ⟨hsurj, hoi⟩ := hR
    rw [Functor.mem_restrictedTopology_iff]
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
        (P := @IsOpenImmersion) (Q := W) S
        (fun _ _ _ _ ↦ IsZariskiLocalAtSource.of_isOpenImmersion _)]
    apply (Scheme.mem_toGrothendieck_smallPretopology _ _).mpr
    intro x
    obtain ⟨i, y, hy⟩ := hsurj x
    refine ⟨ι.obj (Y i), ι.map (f i), y, ?_, hoi i, hy⟩
    exact ⟨Y i, f i, 𝟙 _, ⟨Y i, 𝟙 _, f i, ⟨i⟩, Category.id_comp _⟩,
      (Category.id_comp _).symm⟩

/-! #### Disjoint-union factorization and Bhatt–Scholze Lemma 4.2.4 for `(proAffine P).Over ⊤ S` -/

set_option maxHeartbeats 1600000 in
-- Disjoint union factorization over Spec (∏ Γ(Vᵢ)) elaborates many Spec/sigmaSpec steps.
/-- Given a finite jointly surjective family `f i : V i ⟶ X` in `(proAffine P).Over ⊤ S`,
`W := Spec (∏ᵢ Γ(Vᵢ))` (the disjoint union of the `V i`) factors the family through a single
surjection `q : W ⟶ X` such that the pieces `j i : V i ⟶ W` form a disjoint Zariski cover of
`W`. Works for any `P` coming from a ring-hom property `Q` whose `ind Q` is closed under finite
products (e.g. `IsLocalIso`, `Etale`, `Smooth`, `Syntomic`, `Flat ⊓ FinitePresentation`). -/
lemma exists_surjective_factorization
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q]
    [(proAffine P).HasOfPostcompProperty (proAffine P)]
    [(proAffine P).IsStableUnderComposition]
    (hpi : ∀ {R : Type u} [CommRing R] {I : Type u} [Finite I]
      (A : I → Type u) [∀ i, CommRing (A i)] (f : ∀ i, R →+* A i),
      (∀ i, MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) (CommRingCat.ofHom (f i))) →
      MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)
        (CommRingCat.ofHom (RingHom.pi f)))
    {X : (proAffine P).Over ⊤ S} {ι : Type u} [Finite ι]
    (V : ι → (proAffine P).Over ⊤ S) (f : ∀ i, V i ⟶ X)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((f i).left.base)) :
    ∃ (W : (proAffine P).Over ⊤ S) (q : W ⟶ X) (j : ∀ i, V i ⟶ W),
      Surjective q.left ∧ (∀ i, j i ≫ q = f i) ∧ (∀ i, IsOpenImmersion (j i).left) ∧
      (∀ w : W.left, ∃ i, w ∈ Set.range ((j i).left.base)) ∧
      (Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
        (Set.range ((j l).left.base))) := by
  let R : CommRingCat.{u} := .of (Π i, Γ((V i).left, ⊤))
  let φ : Γ(X.left, ⊤) ⟶ R := CommRingCat.ofHom (RingHom.pi fun i ↦ ((f i).left.appTop).hom)
  have hφ : MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) φ :=
    hpi (fun i ↦ Γ((V i).left, ⊤)) (fun i ↦ ((f i).left.appTop).hom) fun i ↦ by
      have hf : proAffine P (f i).left :=
        MorphismProperty.of_postcomp (W := proAffine P) (W' := proAffine P) _ X.hom X.prop
          (by simpa using (V i).prop)
      exact (proAffine.iff_appTop P).mp hf
  let q₀ : Spec R ⟶ X.left := Spec.map φ ≫ X.left.isoSpec.inv
  have hq₀ : proAffine P q₀ :=
    (MorphismProperty.cancel_right_of_respectsIso (P := proAffine P) _ _).mpr
      ((proAffine.Spec_iff P φ).mpr hφ)
  let W : (proAffine P).Over ⊤ S :=
    MorphismProperty.Over.mk _ (q₀ ≫ X.hom) ((proAffine P).comp_mem _ _ hq₀ X.prop)
  let q : W ⟶ X := MorphismProperty.Over.homMk q₀ rfl trivial
  let e : ∀ i, (V i).left ⟶ Spec R := fun i ↦
    (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ i))
  have he : ∀ i, e i ≫ q₀ = (f i).left := by
    intro i
    have h1 : φ ≫ CommRingCat.ofHom (Pi.evalRingHom _ i) = (f i).left.appTop := by
      ext x
      change (RingHom.pi fun k ↦ ((f k).left.appTop).hom) x i = _
      rw [RingHom.pi_apply]
    change ((V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ i))) ≫
      Spec.map φ ≫ X.left.isoSpec.inv = (f i).left
    rw [Category.assoc, ← Spec.map_comp_assoc, h1, Scheme.isoSpec_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hw : ∀ i, e i ≫ W.hom = (V i).hom := fun i ↦ by
    change e i ≫ q₀ ≫ X.hom = (V i).hom
    rw [← Category.assoc, he i, MorphismProperty.Over.w (f i)]
  let j : ∀ i, V i ⟶ W := fun i ↦ MorphismProperty.Over.homMk (e i) (hw i) trivial
  have hcomp : ∀ i, j i ≫ q = f i := by
    intro i
    apply MorphismProperty.Over.Hom.ext
    rw [MorphismProperty.Comma.comp_left]
    exact he i
  have hoiSpec (i : ι) : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i))) := by
    rw [← ι_sigmaSpec (fun k ↦ Γ((V k).left, ⊤)) i]
    infer_instance
  have hoi : ∀ i, IsOpenImmersion (j i).left := fun i ↦ by
    have hj : (j i).left = (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) := rfl
    rw [hj]
    have := hoiSpec i
    infer_instance
  have hcov : ∀ w : W.left, ∃ i, w ∈ Set.range ((j i).left.base) := by
    intro w
    obtain ⟨p, hp⟩ := (sigmaSpec fun i ↦ Γ((V i).left, ⊤)).surjective w
    obtain ⟨i, y, hy⟩ : ∃ (i : ι) (y : Spec (Γ((V i).left, ⊤))),
        ((sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i) y = p :=
      ⟨_, (sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).covers p⟩
    have h2 : (V i).left.isoSpec.inv ≫ e i =
        Spec.map (CommRingCat.ofHom
          (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) := by
      change (V i).left.isoSpec.inv ≫ (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) = _
      rw [Iso.inv_hom_id_assoc]
    have hmor : (V i).left.isoSpec.inv ≫ (j i).left =
        (sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i ≫
          sigmaSpec fun k ↦ Γ((V k).left, ⊤) := by
      have hj : (j i).left = e i := rfl
      rw [hj, h2, show (sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i =
        Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i from rfl, ι_sigmaSpec]
    refine ⟨i, (V i).left.isoSpec.inv y, ?_⟩
    calc (j i).left ((V i).left.isoSpec.inv y)
        = ((V i).left.isoSpec.inv ≫ (j i).left) y := (Scheme.Hom.comp_apply _ _ _).symm
      _ = ((sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i ≫
            sigmaSpec fun k ↦ Γ((V k).left, ⊤)) y := congrArg (fun g ↦ g y) hmor
      _ = (sigmaSpec fun k ↦ Γ((V k).left, ⊤))
            ((sigmaOpenCover fun k ↦ Spec (Γ((V k).left, ⊤))).f i y) :=
          Scheme.Hom.comp_apply _ _ _
      _ = (sigmaSpec fun k ↦ Γ((V k).left, ⊤)) p := by rw [hy]
      _ = w := hp
  have hq₀surj : Function.Surjective q₀.base := by
    intro x
    obtain ⟨i, y, hy⟩ := hsurj x
    refine ⟨(e i).base y, ?_⟩
    calc q₀.base ((e i).base y) = (e i ≫ q₀).base y := rfl
      _ = (f i).left.base y := by rw [he i]
      _ = x := hy
  have key : ∀ (i : ι) (c : (V i).left),
      (j i).left c =
        (sigmaSpec fun k ↦ Γ((V k).left, ⊤))
          ((Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i) ((V i).left.isoSpec.hom c)) := by
    intro i c
    have hj : (j i).left = (V i).left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)) := rfl
    calc (j i).left c
        = (Spec.map (CommRingCat.ofHom
            (Pi.evalRingHom (fun k ↦ (Γ((V k).left, ⊤) : Type u)) i)))
            ((V i).left.isoSpec.hom c) := by
          rw [hj]; exact Scheme.Hom.comp_apply _ _ _
      _ = (Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i ≫ sigmaSpec fun k ↦ Γ((V k).left, ⊤))
            ((V i).left.isoSpec.hom c) :=
          congrArg (fun g ↦ g ((V i).left.isoSpec.hom c))
            (ι_sigmaSpec (fun k ↦ Γ((V k).left, ⊤)) i).symm
      _ = (sigmaSpec fun k ↦ Γ((V k).left, ⊤))
            ((Sigma.ι (fun k ↦ Spec (Γ((V k).left, ⊤))) i) ((V i).left.isoSpec.hom c)) :=
          Scheme.Hom.comp_apply _ _ _
  have hdisj : Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
      (Set.range ((j l).left.base)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    have hinj : Function.Injective (sigmaSpec fun m ↦ Γ((V m).left, ⊤)).base :=
      (sigmaSpec fun m ↦ Γ((V m).left, ⊤)).isOpenEmbedding.injective
    have heq : (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) k) ((V k).left.isoSpec.hom a) =
        (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) l) ((V l).left.isoSpec.hom b) := by
      apply hinj
      rw [← key k a, ← key l b]
      exact ha.trans hb.symm
    have hd := disjoint_opensRange_sigmaι (fun m ↦ Spec (Γ((V m).left, ⊤))) k l hkl
    have hmem : (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) k) ((V k).left.isoSpec.hom a) ∈
        (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) k).opensRange ⊓
          (Sigma.ι (fun m ↦ Spec (Γ((V m).left, ⊤))) l).opensRange :=
      ⟨⟨_, rfl⟩, ⟨_, heq.symm⟩⟩
    simpa using hd.le_bot hmem
  exact ⟨W, q, j, ⟨hq₀surj⟩, hcomp, hoi, hcov, hdisj⟩

/-- **General Bhatt–Scholze, Lemma 4.2.4**: the sheaf condition for a finite, jointly surjective
family in `(proAffine P).Over ⊤ S` follows from the Zariski sheaf condition together with the
sheaf condition for single surjections. -/
lemma isSheafFor_ofArrows_of_finite
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] [P.IsStableUnderBaseChange]
    [(proAffine P).HasOfPostcompProperty (proAffine P)]
    [(proAffine P).IsStableUnderComposition]
    (hpi : ∀ {R : Type u} [CommRing R] {I : Type u} [Finite I]
      (A : I → Type u) [∀ i, CommRing (A i)] (f : ∀ i, R →+* A i),
      (∀ i, MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) (CommRingCat.ofHom (f i))) →
      MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)
        (CommRingCat.ofHom (RingHom.pi f)))
    {F : ((proAffine P).Over ⊤ S)ᵒᵖ ⥤ Type*}
    (h₁ : Presheaf.IsSheaf (zariskiTopology P S) F)
    (h₂ : ∀ {U V : (proAffine P).Over ⊤ S} (f : U ⟶ V) [Surjective f.left],
      (Presieve.singleton f).IsSheafFor F)
    {X : (proAffine P).Over ⊤ S} {ι : Type u} [Finite ι]
    (V : ι → (proAffine P).Over ⊤ S) (f : ∀ i, V i ⟶ X)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((f i).left.base)) :
    (Presieve.ofArrows V f).IsSheafFor F := by
  have := createsLimitsOfShape_walkingCospan_forget P S
  have := hasPullbacks P S
  replace h₁ := (isSheaf_iff_isSheaf_of_type _ _).mp h₁
  obtain ⟨W, q, j, hq, hcomp, hoi, hcov, -⟩ :=
    exists_surjective_factorization P S hpi V f hsurj
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  have hW : (Presieve.ofArrows V j).IsSheafFor F :=
    (Presieve.isSheafFor_iff_generate _).mpr (h₁ _ (generate_mem_zariskiTopology j hoi hcov))
  rw [Presieve.isSheafFor_arrows_iff] at hW
  obtain ⟨z, hz, hzuniq⟩ := hW x (fun a b Q ga gb hab ↦ hx a b Q ga gb (by
    rw [← hcomp a, ← hcomp b, ← Category.assoc, hab, Category.assoc]))
  have hsep : ∀ {Q : (proAffine P).Over ⊤ S} (g₁ g₂ : Q ⟶ W), g₁ ≫ q = g₂ ≫ q →
      F.map g₁.op z = F.map g₂.op z := by
    intro Q g₁ g₂ hg
    have hAoi : ∀ a : ι, IsOpenImmersion (pullback.fst g₁ (j a)).left := fun a ↦
      MorphismProperty.of_isPullback
        ((IsPullback.of_hasPullback g₁ (j a)).flip.map (toScheme P S)) (hoi a)
    have hBoi : ∀ a b : ι,
        IsOpenImmersion (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b)).left := fun a b ↦
      MorphismProperty.of_isPullback
        ((IsPullback.of_hasPullback (pullback.fst g₁ (j a) ≫ g₂) (j b)).flip.map (toScheme P S))
        (hoi b)
    let r : ∀ p : ι × ι, pullback (pullback.fst g₁ (j p.1) ≫ g₂) (j p.2) ⟶ Q := fun p ↦
      pullback.fst (pullback.fst g₁ (j p.1) ≫ g₂) (j p.2) ≫ pullback.fst g₁ (j p.1)
    have hroi : ∀ p : ι × ι, IsOpenImmersion (r p).left := fun p ↦ by
      have := hAoi p.1
      have := hBoi p.1 p.2
      change IsOpenImmersion
        (pullback.fst (pullback.fst g₁ (j p.1) ≫ g₂) (j p.2) ≫ pullback.fst g₁ (j p.1)).left
      rw [MorphismProperty.Comma.comp_left]
      infer_instance
    have hrcov : ∀ zq : Q.left, ∃ p : ι × ι, zq ∈ Set.range ((r p).left.base) := by
      intro zq
      obtain ⟨a, v₁, hv₁⟩ := hcov (g₁.left.base zq)
      obtain ⟨pA, hpA₁, hpA₂⟩ := exists_left_base_preimage_of_isPullback
        ((IsPullback.of_hasPullback g₁ (j a)).map (toScheme P S)) zq v₁ hv₁.symm
      obtain ⟨b, v₂, hv₂⟩ := hcov (g₂.left.base ((pullback.fst g₁ (j a)).left.base pA))
      obtain ⟨pB, hpB₁, hpB₂⟩ := exists_left_base_preimage_of_isPullback
        ((IsPullback.of_hasPullback (pullback.fst g₁ (j a) ≫ g₂) (j b)).map (toScheme P S))
        pA v₂ (by
          calc (pullback.fst g₁ (j a) ≫ g₂).left.base pA
              = g₂.left.base ((pullback.fst g₁ (j a)).left.base pA) := rfl
            _ = (j b).left.base v₂ := hv₂.symm)
      refine ⟨⟨a, b⟩, pB, ?_⟩
      calc (r (a, b)).left.base pB
          = (pullback.fst g₁ (j a)).left.base
              ((pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b)).left.base pB) := rfl
        _ = (pullback.fst g₁ (j a)).left.base pA := by rw [hpB₁]
        _ = zq := hpA₁
    have hsepZ : (Presieve.ofArrows _ r).IsSeparatedFor F :=
      ((Presieve.isSheafFor_iff_generate _).mpr
        (h₁ _ (generate_mem_zariskiTopology r hroi hrcov))).isSeparatedFor
    refine hsepZ.ext fun Q' g' hg' ↦ ?_
    obtain ⟨p⟩ := hg'
    obtain ⟨a, b⟩ := p
    have e₁ : r (a, b) ≫ g₁ =
        (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.snd g₁ (j a)) ≫ j a := by
      change (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.fst g₁ (j a)) ≫ g₁ = _
      rw [Category.assoc, pullback.condition (f := g₁) (g := j a), Category.assoc]
    have e₂ : r (a, b) ≫ g₂ =
        pullback.snd (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ j b := by
      change (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.fst g₁ (j a)) ≫ g₂ = _
      rw [Category.assoc, pullback.condition (f := pullback.fst g₁ (j a) ≫ g₂) (g := j b)]
    have key : (pullback.fst (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ pullback.snd g₁ (j a)) ≫ f a =
        pullback.snd (pullback.fst g₁ (j a) ≫ g₂) (j b) ≫ f b := by
      rw [← hcomp a, ← hcomp b, ← Category.assoc, ← Category.assoc, ← e₁, ← e₂,
        Category.assoc, Category.assoc, hg]
      simp only [r, Category.assoc]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e₁, e₂]
    simp only [op_comp, Functor.map_comp_apply, hz]
    simpa using hx a b _ _ _ key
  have : Surjective q.left := hq
  have hqsheaf := h₂ q
  rw [← Presieve.ofArrows_pUnit.{0}, Presieve.isSheafFor_arrows_iff] at hqsheaf
  obtain ⟨t, ht, htuniq⟩ := hqsheaf (fun _ ↦ z) fun _ _ Q g₁ g₂ hgq ↦ hsep g₁ g₂ hgq
  refine ⟨t, fun i ↦ ?_, fun t' ht' ↦ ?_⟩
  · rw [← hcomp i, op_comp, Functor.map_comp_apply, ht PUnit.unit, hz i]
  · refine htuniq t' fun _ ↦ ?_
    refine hzuniq (F.map q.op t') fun i ↦ ?_
    rw [← Functor.map_comp_apply, ← op_comp, hcomp i]
    exact ht' i

/-- Any covering sieve in the topology on `(proAffine P).Over ⊤ S` induced from the quasi-compact
`W`-topology on `W.Over ⊤ S` contains a finite jointly surjective family. -/
lemma exists_finite_jointly_surjective_of_mem_topology {W : MorphismProperty Scheme.{u}}
    (hPW : proAffine P ≤ W) [HasPullbacks (W.Over ⊤ S)]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).HasIsos]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).IsStableUnderComposition]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).IsStableUnderBaseChange]
    [(MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).IsCoverDense
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck]
    {X : (proAffine P).Over ⊤ S} {T : Sieve X}
    (hT : T ∈ (MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).inducedTopology
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck X) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → (proAffine P).Over ⊤ S) (f : ∀ i, V i ⟶ X),
      (∀ i, T (f i)) ∧ ∀ x : X.left, ∃ i, x ∈ Set.range ((f i).left.base) := by
  let ιW := MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hPW le_rfl
  let J := (propQCPrecoverage W).comap
    (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)
  have hT' : T.functorPushforward ιW ∈ J.toGrothendieck (ιW.obj X) :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense ιW J.toGrothendieck T).mp hT
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hT'
  obtain ⟨R, hR, hle⟩ := hT'
  rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
  obtain ⟨E, rfl⟩ := hR
  have hmem : (E.toPreZeroHypercover.map
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).presieve₀ ∈
      propQCPrecoverage W X.left := by
    rw [PreZeroHypercover.presieve₀_map]
    exact E.mem₀
  have hqc : QuasiCompactCover (E.toPreZeroHypercover.map
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)) := by
    rw [← Scheme.presieve₀_mem_qcPrecoverage_iff]
    exact hmem.1
  have hcompact : IsCompact ((⊤ : X.left.Opens) : Set X.left) := by
    rw [TopologicalSpace.Opens.coe_top]
    exact isCompact_univ
  obtain ⟨n, a, Vo, hVo, hcov⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact
    (E.toPreZeroHypercover.map
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)) (U := ⊤) hcompact
  have hpush : ∀ k : Fin n, ∃ (Z : (proAffine P).Over ⊤ S) (t : Z ⟶ X)
      (l : E.X (a k) ⟶ ιW.obj Z),
      T t ∧ E.f (a k) = l ≫ ιW.map t := fun k ↦ hle _ _ (Presieve.ofArrows.mk (a k))
  choose Z t l ht hfac using hpush
  refine ⟨ULift.{u} (Fin n), inferInstance, fun k ↦ Z k.down, fun k ↦ t k.down,
    fun k ↦ ht k.down, ?_⟩
  intro x
  have hx : x ∈ ((⊤ : X.left.Opens) : Set X.left) := by
    rw [TopologicalSpace.Opens.coe_top]
    trivial
  rw [← hcov] at hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨w, -, hw⟩ := hk
  refine ⟨⟨k⟩, (l k).left.base w, ?_⟩
  have h1 : (E.f (a k)).left = (l k).left ≫ (ιW.map (t k)).left := by
    rw [hfac k]
    rfl
  have h2 : (E.f (a k)).left.base w = x := hw
  rw [h1] at h2
  exact h2

/-- A presheaf of types on `(proAffine P).Over ⊤ S` is a sheaf for the topology induced from
the quasi-compact `W`-topology iff it is a Zariski sheaf and satisfies the sheaf condition for
single surjective morphisms. -/
lemma isSheaf
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] [P.IsStableUnderBaseChange]
    [(proAffine P).HasOfPostcompProperty (proAffine P)]
    [(proAffine P).IsStableUnderComposition]
    (hpi : ∀ {R : Type u} [CommRing R] {I : Type u} [Finite I]
      (A : I → Type u) [∀ i, CommRing (A i)] (f : ∀ i, R →+* A i),
      (∀ i, MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) (CommRingCat.ofHom (f i))) →
      MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)
        (CommRingCat.ofHom (RingHom.pi f)))
    {W : MorphismProperty Scheme.{u}} (hPW : proAffine P ≤ W) [HasPullbacks (W.Over ⊤ S)]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).HasIsos]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).IsStableUnderComposition]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).IsStableUnderBaseChange]
    [(MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).IsCoverDense
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck]
    {F : ((proAffine P).Over ⊤ S)ᵒᵖ ⥤ Type*}
    (h₁ : Presheaf.IsSheaf (zariskiTopology P S) F)
    (h₂ : ∀ {U V : (proAffine P).Over ⊤ S} (f : U ⟶ V) [Surjective f.left],
      (Presieve.singleton f).IsSheafFor F) :
    Presheaf.IsSheaf
      ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl).inducedTopology
        ((propQCPrecoverage W).comap
          (MorphismProperty.Over.forget W ⊤ S ⋙
            CategoryTheory.Over.forget S)).toGrothendieck) F := by
  have := createsLimitsOfShape_walkingCospan_forget P S
  have := hasPullbacks P S
  rw [isSheaf_iff_isSheaf_of_type]
  intro X T hT
  obtain ⟨ι, _, V, f, hmem, hsurj⟩ :=
    exists_finite_jointly_surjective_of_mem_topology P S hPW hT
  refine Presieve.IsSheafFor.of_le (R := Presieve.ofArrows V f) ?_
    (isSheafFor_ofArrows_of_finite P S hpi h₁ h₂ V f hsurj) ?_
  · rintro Y g ⟨i⟩
    exact hmem i
  · intro Y g hg
    have hsurj' : ∀ y : Y.left, ∃ i, y ∈ Set.range ((pullback.snd (f i) g).left.base) := by
      intro y
      obtain ⟨i, v, hv⟩ := hsurj (g.left.base y)
      obtain ⟨p, -, hp⟩ := exists_left_base_preimage_of_isPullback
        ((IsPullback.of_hasPullback (f i) g).map (toScheme P S)) v y hv
      exact ⟨i, p, hp⟩
    refine ((isSheafFor_ofArrows_of_finite P S hpi h₁ h₂ _ _ hsurj').isSeparatedFor).of_le ?_
    rintro Q' h' ⟨i⟩
    exact ⟨V i, pullback.fst (f i) g, f i, ⟨i⟩, pullback.condition⟩

/-- `minimalPrecoverage P S` generates the topology on `(proAffine P).Over ⊤ S` induced from
the quasi-compact `W`-topology on `W.Over ⊤ S`. -/
lemma generates_minimalPrecoverage
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] [P.IsStableUnderBaseChange]
    [(proAffine P).HasOfPostcompProperty (proAffine P)]
    [(proAffine P).IsStableUnderComposition]
    (hpi : ∀ {R : Type u} [CommRing R] {I : Type u} [Finite I]
      (A : I → Type u) [∀ i, CommRing (A i)] (f : ∀ i, R →+* A i),
      (∀ i, MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) (CommRingCat.ofHom (f i))) →
      MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)
        (CommRingCat.ofHom (RingHom.pi f)))
    {W : MorphismProperty Scheme.{u}}
    [W.ContainsIdentities] [IsZariskiLocalAtSource W]
    (hPW : proAffine P ≤ W) [HasPullbacks (W.Over ⊤ S)]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).HasIsos]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).IsStableUnderComposition]
    [((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).IsStableUnderBaseChange]
    [(MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).IsCoverDense
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck] :
    (minimalPrecoverage P S).Generates
      ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl).inducedTopology
        ((propQCPrecoverage W).comap
          (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck) := by
  have := createsLimitsOfShape_walkingCospan_forget P S
  have := hasPullbacks P S
  have := isStableUnderBaseChange_zariskiPrecoverage P S
  refine ⟨?_, ?_⟩
  · rw [minimalPrecoverage, sup_le_iff]
    refine ⟨?_, ?_⟩
    · refine le_trans inf_le_right ?_
      intro X R hR
      simp only [GrothendieckTopology.mem_toPrecoverage_iff,
        Functor.mem_inducedTopology_iff_of_isCoverDense]
      rw [← Sieve.generate_map_eq_functorPushforward]
      refine Precoverage.generate_mem_toGrothendieck ?_
      rw [Precoverage.mem_comap_iff, ← Presieve.map_comp]
      rw [zariskiPrecoverage, Precoverage.mem_comap_iff] at hR
      exact zariskiPrecoverage_le_propQCPrecoverage _ hR
    · rintro X R ⟨⟨Y, f, rfl⟩, hf⟩
      simp only [MorphismProperty.singleton_mem_precoverage] at hf
      simp only [GrothendieckTopology.mem_toPrecoverage_iff,
        Functor.mem_inducedTopology_iff_of_isCoverDense]
      rw [← Sieve.generate_map_eq_functorPushforward]
      refine Precoverage.generate_mem_toGrothendieck ?_
      simp only [Presieve.map_singleton, Precoverage.mem_comap_iff, Functor.comp_obj,
        Over.forget_obj, Functor.comp_map, Comma.forget_map, Over.forget_map]
      have hfP : proAffine P f.left :=
        MorphismProperty.of_postcomp (W := proAffine P) (W' := proAffine P) _ X.hom X.prop
          (by simpa using Y.prop)
      exact f.left.singleton_mem_propQCPrecoverage (hPW _ hfP)
  · intro F hF
    rw [← isSheaf_iff_isSheaf_of_type]
    refine isSheaf P S hpi hPW ?_ ?_
    · rw [isSheaf_iff_isSheaf_of_type]
      intro X R hR
      rw [zariskiTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
      simp_rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
      obtain ⟨_, ⟨𝒰, _, rfl⟩, hle⟩ := hR
      obtain ⟨ι, hι, s, hs⟩ := Scheme.OpenCover.exists_finite_restrictIndex_mem (X := X.left)
        (𝒰.map _ le_rfl)
      let 𝒱 : (zariskiPrecoverage P S).ZeroHypercover X :=
        ⟨𝒰.restrictIndex s, by
          simp only [zariskiPrecoverage, Precoverage.mem_comap_iff, Functor.comp_obj,
            Over.forget_obj, Presieve.map_ofArrows, PreZeroHypercover.restrictIndex_f,
            Functor.comp_map, Comma.forget_map, Over.forget_map]
          exact hs⟩
      have : Finite 𝒱.I₀ := hι
      refine Presieve.IsSheafFor.of_le (R := 𝒱.presieve₀) (le_trans (by simp [𝒱]) hle) ?_ ?_
      · apply hF
        refine .inl ⟨?_, 𝒱.mem₀⟩
        simp [Set.finite_range]
      · intro Y f hf
        rw [← Sieve.pullbackArrows_comm, ← Presieve.isSeparatedFor_iff_generate]
        rw [← 𝒱.presieve₀_pullback₁]
        apply (hF _ _).isSeparatedFor
        refine .inl ⟨?_, (𝒱.pullback₂ _).mem₀⟩
        have : Finite (PreZeroHypercover.pullback₂ f 𝒱.toPreZeroHypercover).I₀ := hι
        simpa [Precoverage.mem_finite_iff] using Set.finite_range
          (fun i ↦ (⟨(PreZeroHypercover.pullback₂ f 𝒱.toPreZeroHypercover).X i,
            pullback.snd (𝒱.f i) f⟩ : Σ Y, Y ⟶ _))
    · intro U V f hf
      apply hF
      exact .inr ⟨by simp, by simpa⟩

/-! #### Relative presentability of `minimalPrecoverage P S` along `toAffinePro P S` -/

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
-- The arrow-refinement construction elaborates many large pullback presentations.
/-- Single surjective morphisms in `(proAffine P).Over ⊤ S` are relatively presentable by
covering sieves in `affineOverTopology P S`, whenever `P ≤ Flat ⊓ LocallyOfFinitePresentation`
is Zariski-local, multiplicative, stable under base change, and cancels from the right. -/
lemma singleton_inf_le_relativelyPresentable
    [P.IsMultiplicative] [IsZariskiLocalAtSource P]
    [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
    [(proAffine P).IsStableUnderComposition] [(proAffine P).HasOfPostcompProperty (proAffine P)]
    (hFlat : P ≤ @Flat) (hLfp : P ≤ @LocallyOfFinitePresentation)
    [PreservesCofilteredLimitsOfSize.{u, u} (toScheme P S)] :
    (Precoverage.singleton ((proAffine P).Over ⊤ S) ⊓
      MorphismProperty.precoverage fun _ _ f ↦ Surjective f.left) ≤
      Precoverage.relativelyPresentable.{u}
        (toAffinePro P S) (affineOverTopology P S) := by
  have := createsLimitsOfShape_walkingCospan_forget P S
  have := hasPullbacks P S
  have := preservesLimitsOfShape_walkingCospan_toAffinePro P S
  rintro X R ⟨⟨Y, f, rfl⟩, hf⟩
  obtain ⟨J, _, _, pY, pX, hom, rfl⟩ := exists_relativeLimitPresentation_hom P S hLfp f
  simp only [MorphismProperty.singleton_mem_precoverage] at hf
  let GX : J ⥤ Scheme.{u} := (pX.diag ⋙ toAffinePro P S) ⋙ toScheme P S
  let GY : J ⥤ Scheme.{u} := (pY.diag ⋙ toAffinePro P S) ⋙ toScheme P S
  have hcX : IsLimit ((toScheme P S).mapCone pX.cone) :=
    isLimitOfPreserves (toScheme P S) pX.isLimit
  let g : GY ⟶ GX :=
    Functor.whiskerRight (Functor.whiskerRight hom.natTrans (toAffinePro P S)) (toScheme P S)
  have hPg (k : J) : P (g.app k) := by
    have h1 : P ((toAffinePro P S).map (hom.natTrans.app k)).left := by
      refine MorphismProperty.of_postcomp (W := P) (W' := P) _
        ((toAffinePro P S).obj (pX.diag.obj k)).hom ?_ ?_
      · exact (pX.diag.obj k).prop
      · rw [MorphismProperty.Over.w ((toAffinePro P S).map (hom.natTrans.app k))]
        exact (pY.diag.obj k).prop
    exact h1
  have hopen (k : J) : IsOpenMap (g.app k).base := by
    have : Flat (g.app k) := hFlat _ (hPg k)
    have : LocallyOfFinitePresentation (g.app k) := hLfp _ (hPg k)
    exact isOpenMap_of_generalizingMap _ (Flat.generalizingMap _)
  have heq : IsLimit.map ((toScheme P S).mapCone pY.cone) hcX g = (toScheme P S).map hom.map := by
    apply hcX.hom_ext
    intro k
    rw [IsLimit.map_π]
    have h2 := congrArg (toScheme P S).map (hom.map_π k)
    simp only [Functor.map_comp] at h2
    exact h2.symm
  have hsurjlim : Surjective (IsLimit.map ((toScheme P S).mapCone pY.cone) hcX g) := by
    rw [heq]
    exact hf
  have haff (i : J) : IsAffine (GX.obj i) :=
    inferInstanceAs (IsAffine ((toAffinePro P S).obj (pX.diag.obj i)).left)
  have (i : J) : CompactSpace (GX.obj i) := by
    have : IsAffine (GX.obj i) := haff i
    infer_instance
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
      GY ((toScheme P S).mapCone pY.cone) GX ((toScheme P S).mapCone pX.cone) hcX g k
      (hopen k).isOpen_range hsurjlim
    exact ⟨m, w, hw⟩
  have hAcof : IsCofiltered Φ.FullSubcategory :=
    CategoryTheory.ArrowRefinement.isCofiltered Φ hpre hex
  let presBase := pX.arrowRefinementBase (toAffinePro P S) Φ hpre hex
  let presPull := pX.arrowRefinementPullback (toAffinePro P S) pY hom Φ hpre hex
  let coverHom : presPull.Hom presBase :=
    pX.arrowRefinementHom (toAffinePro P S) pY hom Φ hpre hex
  have hcover : coverHom.map = hom.map :=
    pX.arrowRefinementHom_map (toAffinePro P S) pY hom Φ hpre hex
  have hsurjU (u : Φ.FullSubcategory) : Function.Surjective
      ((affineOverToScheme P S).map
        (pullback.fst (pX.diag.map u.obj.hom) (hom.natTrans.app u.obj.right))).base := by
    have hpb := (IsPullback.of_hasPullback (pX.diag.map u.obj.hom)
      (hom.natTrans.app u.obj.right)).map (affineOverToScheme P S)
    intro x
    have hx : ((affineOverToScheme P S).map (pX.diag.map u.obj.hom)) x ∈
        Set.range ((affineOverToScheme P S).map (hom.natTrans.app u.obj.right)).base := by
      have hΦ : Φ u.obj := u.property
      exact hΦ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    refine ⟨hpb.isoPullback.inv z, ?_⟩
    calc ((affineOverToScheme P S).map (pullback.fst _ _)) (hpb.isoPullback.inv z)
        = (hpb.isoPullback.inv ≫
            (affineOverToScheme P S).map (pullback.fst _ _)) z :=
          (Scheme.Hom.comp_apply _ _ _).symm
      _ = (pullback.fst ((affineOverToScheme P S).map (pX.diag.map u.obj.hom))
            ((affineOverToScheme P S).map (hom.natTrans.app u.obj.right))) z :=
          congrArg (fun q ↦ q z) hpb.isoPullback_inv_fst
      _ = x := hz1
  suffices h : ∀ (t : Y ⟶ X), coverHom.map = t →
      Presieve.singleton t ∈
        Precoverage.relativelyPresentable.{u} (toAffinePro P S)
          (affineOverTopology P S) X by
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
  refine (affineOverTopology P S).superset_covering ?_
    (generate_singleton_mem_affineOverTopology P S
      (pullback.fst (pX.diag.map u.obj.hom) (hom.natTrans.app u.obj.right)) (hsurjU u))
  rw [Sieve.generate_le_iff]
  rintro Z gz ⟨⟩
  exact ⟨_, 𝟙 _, _,
    Presieve.ofArrows.mk (⟨⟨_, t⟩, Presieve.singleton.mk⟩ :
      (Presieve.singleton t).preZeroHypercover.I₀),
    (Category.id_comp _).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The coverings in `minimalPrecoverage P S` can be written as cofiltered limits of coverings
in `affineOverTopology P S`. -/
lemma minimalPrecoverage_le_relativelyPresentable
    [P.IsMultiplicative] [IsZariskiLocalAtSource P]
    [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
    [(proAffine P).IsStableUnderComposition] [(proAffine P).HasOfPostcompProperty (proAffine P)]
    (hFlat : P ≤ @Flat) (hLfp : P ≤ @LocallyOfFinitePresentation)
    [PreservesCofilteredLimitsOfSize.{u, u} (toScheme P S)] :
    minimalPrecoverage P S ≤
      Precoverage.relativelyPresentable.{u}
        (toAffinePro P S) (affineOverTopology P S) := by
  have := createsLimitsOfShape_walkingCospan_forget P S
  have := hasPullbacks P S
  have := preservesLimitsOfShape_walkingCospan_toAffinePro P S
  rw [minimalPrecoverage, sup_le_iff]
  refine ⟨?_, ?_⟩
  · intro X R hR
    let 𝒰 := Precoverage.ZeroHypercover.mk R.preZeroHypercover (by simpa)
    obtain ⟨J, _, _, ⟨pres⟩⟩ := exists_relativeLimitPresentation X
    let 𝒰' : X.left.OpenCover := 𝒰.map (toScheme P S) inf_le_right
    have : ∀ (i : 𝒰'.I₀), IsAffine (𝒰'.X i) := fun i ↦ (𝒰.X i).prop.isAffine
    have : ∀ (i : J), IsAffine ((pres.diag ⋙ affineOverToScheme P S).obj i) := by
      dsimp [affineOverToScheme]
      infer_instance
    let x := (toScheme P S).mapCone pres.cone
    have : Finite 𝒰'.I₀ := hR.left
    obtain ⟨i, A, v, hv, g, hg⟩ := 𝒰'.exists_of_isCofiltered_of_finite
      (pres.diag ⋙ affineOverToScheme P S) x (isLimitOfPreserves _ pres.isLimit)
    have _ (a) : IsOpenImmersion (v a) := hv.right ⟨a⟩
    let V (a : 𝒰.I₀) : P.CostructuredArrow ⊤ Scheme.Spec S :=
      affineOverMk (v a ≫ (pres.diag.obj i).hom)
        (P.comp_mem _ _ (IsZariskiLocalAtSource.of_isOpenImmersion _) (pres.diag.obj i).prop)
    let v' (a : 𝒰.I₀) : V a ⟶ pres.diag.obj i :=
      MorphismProperty.CostructuredArrow.homMk (Spec.preimage (v a)).op trivial (by simp [V])
    let g' (a : 𝒰.I₀) : 𝒰.X a ⟶ (toAffinePro P S).obj (V a) := by
      refine MorphismProperty.Over.homMk (g a) ?_ trivial
      have h1 : (𝒰.f a).left ≫ X.hom = (𝒰.X a).hom := MorphismProperty.Over.w (𝒰.f a)
      have h2 : (pres.π.app i).left ≫ (pres.diag.obj i).hom = X.hom :=
        MorphismProperty.Over.w (pres.π.app i)
      change g a ≫ v a ≫ (pres.diag.obj i).hom = (𝒰.X a).hom
      rw [(hg a).w_assoc]
      exact (congrArg (· ≫ (pres.diag.obj i).hom) (rfl : (𝒰'.f a) ≫ (x.π.app i) =
        (𝒰.f a).left ≫ (pres.π.app i).left)).trans
        ((Category.assoc _ _ _).trans ((congrArg ((𝒰.f a).left ≫ ·) h2).trans h1))
    let 𝒱 : Scheme.OpenCover (Spec (pres.diag.obj _).left.unop) := ⟨⟨_, _, v⟩, hv⟩
    let covpres : 𝒰.RelativeLimitPresentation (toAffinePro P S) (Over i) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact pres.precomp (Over.forget i)
      · intro a
        refine pres.restrict (v' a) _ (g' a) (𝒰.f a) ?_
        refine IsPullback.of_map_of_faithful (toScheme P S) ?_
        have hv' : (toScheme P S).map ((toAffinePro P S).map (v' a)) = v a := by
          dsimp [toScheme, toAffinePro, v']
          exact Spec.map_preimage (v a)
        rw [hv']
        exact hg a
      · intro a
        apply RelativeLimitPresentation.restrictHom
      · simp
    refine ⟨Over i, inferInstance, inferInstance, covpres, ?_⟩
    intro a
    apply affineOverZariskiTopology_le_affineOverTopology
    let iso : (covpres.preZeroHypercover a).map (affineOverToScheme P S) ≅
        (𝒱.pullback₁ (Spec.map (pres.diag.map a.hom).left.unop)).toPreZeroHypercover := by
      refine PreZeroHypercover.isoMk (.refl _) ?_ ?_
      · intro k
        dsimp [covpres, 𝒱]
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
        simp only [Functor.comp_obj, Over.forget_obj, Spec_obj, Spec_map, id_eq,
          Iso.trans_hom, Functor.mapIso_hom, PreservesPullback.iso_hom, pullback.congrHom_hom,
          Category.assoc, PreZeroHypercover.map_f,
          PreZeroHypercover.RelativeLimitPresentation.preZeroHypercover_f, Functor.comp_map,
          Comma.forget_map, Over.forget_map, 𝒱]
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
  · exact singleton_inf_le_relativelyPresentable P S hFlat hLfp

/-! #### Preservation of relative filtered colimits by left Kan extensions (Regime 2) -/

/-- The presheaf left Kan extension of any presheaf `F : (P.Over ⊤ S)ᵒᵖ ⥤ A` along
`P.Over ⊤ S ⥤ W.Over ⊤ S` preserves relative filtered colimits along `toAffinePro P S` after
restricting to `(proAffine P).Over ⊤ S`.

This is completely cancellation-free (`Regime 2`) and works for any coefficient category `A`
admitting pointwise left Kan extensions. -/
lemma preservesRelativeFilteredColimits_lan_changeProp
    {W : MorphismProperty Scheme.{u}} (hPW : P ≤ W) (hproW : proAffine P ≤ W)
    (hLfp : P ≤ @LocallyOfFinitePresentation)
    [PreservesCofilteredLimitsOfSize.{u, u} (toScheme P S)]
    {A : Type*} [Category* A] (F : (P.Over ⊤ S)ᵒᵖ ⥤ A)
    [∀ G : (P.Over ⊤ S)ᵒᵖ ⥤ A,
      (MorphismProperty.Over.changeProp (P := P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl).op.HasPointwiseLeftKanExtension G] :
    Functor.PreservesRelativeFilteredColimits.{u} (toAffinePro P S)
      ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
          S hproW le_rfl).op ⋙
        (MorphismProperty.Over.changeProp (P := P) (P' := W) (Q := ⊤) (Q' := ⊤)
          S hPW le_rfl).op.lan.obj F) := by
  let ι_D := MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hproW le_rfl
  let ι_C := MorphismProperty.CostructuredArrow.toOver P Scheme.Spec S
  let u := MorphismProperty.Over.changeProp (P := P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hPW le_rfl
  have : PreservesCofilteredLimitsOfSize.{u, u} ι_D :=
    preservesCofilteredLimitsOfSize_changeProp P S hproW
  let e : toAffinePro P S ⋙ ι_D ≅ ι_C ⋙ u := NatIso.ofComponents fun _ ↦ Iso.refl _
  refine Functor.PreservesRelativeFilteredColimits.of_lan_comp
    (toAffinePro P S) ι_C ι_D u e F fun K c hc X ↦ ?_
  have hcOver : IsLimit ((MorphismProperty.Over.forget W ⊤ S).mapCone (ι_D.mapCone c)) :=
    isLimitOfReflects (CategoryTheory.Over.forget S)
      ((isLimitOfPreserves (toScheme P S) hc).ofIsoLimit
        (Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm))
  have : ∀ {i j} (f : i ⟶ j), IsAffineHom
      ((((K ⋙ toAffinePro P S) ⋙ ι_D) ⋙
        MorphismProperty.Over.forget W ⊤ S).map f).left :=
    fun f ↦ inferInstanceAs (IsAffineHom ((toAffinePro P S).map (K.map f)).left)
  have : ∀ i, CompactSpace
      ((((K ⋙ toAffinePro P S) ⋙ ι_D) ⋙
        MorphismProperty.Over.forget W ⊤ S).obj i).left :=
    fun i ↦ inferInstanceAs (CompactSpace ((toAffinePro P S).obj (K.obj i)).left)
  have : ∀ i, QuasiSeparatedSpace
      ((((K ⋙ toAffinePro P S) ⋙ ι_D) ⋙
        MorphismProperty.Over.forget W ⊤ S).obj i).left :=
    fun i ↦ inferInstanceAs (QuasiSeparatedSpace ((toAffinePro P S).obj (K.obj i)).left)
  have : LocallyOfFinitePresentation ((MorphismProperty.Over.forget W ⊤ S).obj (u.obj X)).hom :=
    hLfp _ X.prop
  have := Scheme.preservesColimit_yoneda
    (((K ⋙ toAffinePro P S) ⋙ ι_D) ⋙ MorphismProperty.Over.forget W ⊤ S)
    ((MorphismProperty.Over.forget W ⊤ S).obj (u.obj X))
  have hyon : IsColimit
      ((yoneda.obj ((MorphismProperty.Over.forget W ⊤ S).obj (u.obj X))).mapCocone
        ((MorphismProperty.Over.forget W ⊤ S).mapCone (ι_D.mapCone c)).op) :=
    isColimitOfPreserves _ hcOver.op
  exact IsColimit.mapCoconeEquiv (overForgetOpCompYonedaIso W (u.obj X)) (by exact hyon)

end AffinePro

end AlgebraicGeometry.Scheme
