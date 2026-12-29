/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Proetale.Mathlib.CategoryTheory.Limits.MorphismProperty
import Proetale.Mathlib.CategoryTheory.MorphismProperty.Ind
import Proetale.Mathlib.CategoryTheory.MorphismProperty.IndSpreads
import Proetale.Mathlib.CategoryTheory.MorphismProperty.OfObjectProperty

/-!
# Pro-affine-`P` morphisms of schemes

For any morphism property `P : MorphismProperty Scheme.{u}`, we define the property `proAffine P`
of morphisms `f : X ⟶ S` that can be written as a cofiltered limit `lim Xᵢ ⟶ S` of affine
`P`-morphisms `Xᵢ ⟶ S`.

Most properties require no cancellation (`HasOfPostcompProperty`) on `P` and therefore apply
equally to Regime 1 (`Etale`, `IsOpenImmersion`) and Regime 2 (`Smooth`, `Syntomic`,
`Flat ⊓ LocallyOfFinitePresentation`):

- `proAffine.of_isAffine` and `proAffine.isAffine`: affine `P`-morphisms are `proAffine P`, and
  the domain of a `proAffine P` morphism is affine.
- `proAffine_Spec_iff` and `proAffine_iff_appTop`: when `P` is given by a ring-hom property `Q`
  (`HasRingHomProperty P Q`), a morphism between affine schemes is `proAffine P` iff its map on
  global sections is `ind Q`.
- `proAffine.isStableUnderBaseChangeAlong` and closure of `(proAffine P).overObj S` under
  cospan limits (`WalkingCospan`) in `Over S`.
- `proAffine.comp_of_isAffine_target`: composition stability over affine targets whenever
  `ind Q` is stable under composition (cancellation-free).

Under the additional Regime-1 cancellation hypothesis `[P.HasOfPostcompProperty P]`, we also
obtain `proAffine.app_mem`, `proAffine.hasOfPostcompProperty`, and full
`proAffine.isStableUnderComposition` over arbitrary targets.
-/

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

/-- The property of morphisms of schemes of the form `lim Xᵢ ⟶ S` where each `Xᵢ` is
absolutely affine and `Xᵢ ⟶ S` satisfies `P`. -/
def proAffine (P : MorphismProperty Scheme.{u}) : MorphismProperty Scheme.{u} :=
  MorphismProperty.pro.{u} (P ⊓ .ofObjectProperty (IsAffine ·) ⊤)

/-- `IsAffine` is closed under isomorphisms of schemes. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) (IsAffine ·) where
  of_iso e h := (IsAffine.iff_of_isIso e.hom).mp h

namespace proAffine

variable {P : MorphismProperty Scheme.{u}}

lemma of_isAffine {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y) (hf : P f) :
    proAffine P f :=
  MorphismProperty.le_pro _ _ ⟨hf, ⟨‹_›, trivial⟩⟩

/-- The domain of a `proAffine P` morphism is affine. -/
lemma isAffine {X S : Scheme.{u}} {f : X ⟶ S} (hf : proAffine P f) :
    IsAffine X := by
  obtain ⟨J, _, _, D, t, s, hs, hts⟩ := hf
  have hAff (j : J) : IsAffine (D.obj j) := ofObjectProperty_top_right_iff.mp (hts j).1.2
  exact Scheme.isAffine_of_isLimit (Cone.mk _ s) hs

instance [P.RespectsIso] : (proAffine P).RespectsIso := by
  rw [proAffine, pro_eq_unop_ind_op]
  infer_instance

/-- For any `MorphismProperty Scheme` `P` coming from a ring-hom property `Q` via
`HasRingHomProperty`, a morphism `Spec.map f` between affine schemes lies in `proAffine P`
if and only if `f` lies in `ind (RingHom.toMorphismProperty @Q)`. -/
lemma Spec_iff (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] {R S : CommRingCat.{u}} (f : R ⟶ S) :
    proAffine P (Spec.map f) ↔
      MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨J, _, _, D, t, s, hs, hts⟩ := h
    have hAff (j : J) : IsAffine (D.obj j) :=
      ofObjectProperty_top_right_iff.mp (hts j).1.2
    let Φ : Jᵒᵖ ⥤ CommRingCat.{u} := D.op ⋙ Scheme.Γ
    let σ (j' : Jᵒᵖ) : Φ.obj j' ⟶ S :=
      Spec.preimage (s.app j'.unop ≫ (D.obj j'.unop).isoSpec.hom)
    let τ (j' : Jᵒᵖ) : R ⟶ Φ.obj j' :=
      Spec.preimage ((D.obj j'.unop).isoSpec.inv ≫ t.app j'.unop)
    have hSpec_σ (j' : Jᵒᵖ) :
        Spec.map (σ j') = s.app j'.unop ≫ (D.obj j'.unop).isoSpec.hom :=
      Spec.map_preimage _
    have hSpec_τ (j' : Jᵒᵖ) :
        Spec.map (τ j') = (D.obj j'.unop).isoSpec.inv ≫ t.app j'.unop :=
      Spec.map_preimage _
    let τNat : (Functor.const Jᵒᵖ).obj R ⟶ Φ :=
      { app := τ
        naturality := fun j' k' α ↦ by
          have : IsAffine (D.obj j'.unop) := hAff j'.unop
          have : IsAffine (D.obj k'.unop) := hAff k'.unop
          dsimp
          rw [Category.id_comp]
          apply Spec.map_injective
          rw [Spec.map_comp, hSpec_τ k', hSpec_τ j']
          have htn : t.app k'.unop = D.map α.unop ≫ t.app j'.unop := by
            have := t.naturality α.unop
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this
            exact this.symm
          have hΦmap : Φ.map α = (D.map α.unop).appTop := Scheme.Γ_map_op (D.map α.unop)
          rw [htn, hΦmap]
          exact (Scheme.isoSpec_inv_naturality_assoc (D.map α.unop) (t.app j'.unop)).symm }
    let σNat : Φ ⟶ (Functor.const Jᵒᵖ).obj S :=
      { app := σ
        naturality := fun j' k' α ↦ by
          have : IsAffine (D.obj j'.unop) := hAff j'.unop
          have : IsAffine (D.obj k'.unop) := hAff k'.unop
          dsimp
          rw [Category.comp_id]
          apply Spec.map_injective
          rw [Spec.map_comp, hSpec_σ k', hSpec_σ j']
          have hsn : s.app j'.unop = s.app k'.unop ≫ D.map α.unop := by
            have := s.naturality α.unop
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
            exact this
          have hΦmap : Φ.map α = (D.map α.unop).appTop := Scheme.Γ_map_op (D.map α.unop)
          rw [hsn, hΦmap, Category.assoc, Scheme.isoSpec_hom_naturality, ← Category.assoc] }
    let legSpec (c' : Cocone Φ) (i : J) : Spec c'.pt ⟶ D.obj i :=
      Spec.map (c'.ι.app (Opposite.op i)) ≫ (D.obj i).isoSpec.inv
    let mkScheme (c' : Cocone Φ) : Cone D :=
      { pt := Spec c'.pt
        π :=
          { app := legSpec c'
            naturality := fun i i' α ↦ by
              have : IsAffine (D.obj i) := hAff i
              have : IsAffine (D.obj i') := hAff i'
              dsimp only [legSpec, Functor.const_obj_obj, Functor.const_obj_map]
              rw [Category.id_comp]
              have hcnat : Φ.map α.op ≫ c'.ι.app (Opposite.op i) =
                  c'.ι.app (Opposite.op i') := by
                have := c'.ι.naturality α.op
                simp only [Functor.const_obj_obj, Functor.const_obj_map,
                  Category.comp_id] at this
                exact this
              have hΦmap : Φ.map α.op = (D.map α).appTop := Scheme.Γ_map_op (D.map α)
              rw [hΦmap] at hcnat
              rw [← hcnat, Spec.map_comp, Category.assoc,
                Scheme.isoSpec_inv_naturality, ← Category.assoc] } }
    refine ⟨Jᵒᵖ, inferInstance, inferInstance, Φ, τNat, σNat, ?_, fun j' ↦ ⟨?_, ?_⟩⟩
    · refine
        { desc := fun c' ↦ Spec.preimage (hs.lift (mkScheme c'))
          fac := fun c' j' ↦ ?_
          uniq := fun c' m hm ↦ ?_ }
      · apply Spec.map_injective
        have : IsAffine (D.obj j'.unop) := hAff j'.unop
        have hliftFac : hs.lift (mkScheme c') ≫ s.app j'.unop =
            Spec.map (c'.ι.app (Opposite.op j'.unop)) ≫
              (D.obj j'.unop).isoSpec.inv := hs.fac (mkScheme c') j'.unop
        rw [Spec.map_comp, Spec.map_preimage, hSpec_σ, ← Category.assoc, hliftFac,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · apply Spec.map_injective
        refine (hs.uniq (mkScheme c') (Spec.map m) ?_).trans
          (Spec.map_preimage (hs.lift (mkScheme c'))).symm
        intro i
        have : IsAffine (D.obj i) := hAff i
        have hmi : σNat.app (Opposite.op i) ≫ m = c'.ι.app (Opposite.op i) :=
          hm (Opposite.op i)
        have hcπ : Spec.map (c'.ι.app (Opposite.op i)) =
            Spec.map m ≫ s.app i ≫ (D.obj i).isoSpec.hom := by
          rw [← hSpec_σ (Opposite.op i), ← Spec.map_comp, hmi]
        have hmkπ : (mkScheme c').π.app i =
            Spec.map (c'.ι.app (Opposite.op i)) ≫ (D.obj i).isoSpec.inv := rfl
        rw [hmkπ, hcπ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · exact (HasRingHomProperty.Spec_iff (P := P)).mp <| by
        rw [hSpec_τ]
        exact MorphismProperty.RespectsIso.precomp _ _ _ (hts j'.unop).1.1
    · apply Spec.map_injective
      rw [Spec.map_comp, hSpec_σ, hSpec_τ, Category.assoc, ← Category.assoc _ _ (t.app _),
        Iso.hom_inv_id, Category.id_comp]
      exact (hts j'.unop).2
  · obtain ⟨J, _, _, D, t, s, hs, hts⟩ := h
    refine ⟨Jᵒᵖ, inferInstance, inferInstance, D.op ⋙ Scheme.Spec,
      { app j' := Spec.map (t.app j'.unop)
        naturality := fun j' k' α ↦ by
          dsimp
          have := t.naturality α.unop
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
          rw [Category.comp_id, ← Spec.map_comp, ← this] },
      { app j' := Spec.map (s.app j'.unop)
        naturality := fun j' k' α ↦ by
          dsimp
          have := s.naturality α.unop
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this
          rw [Category.id_comp, ← Spec.map_comp, this] },
      ?_, fun j' ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
    · let c : Cocone D := Cocone.mk _ s
      have hSpecLimit : IsLimit (Scheme.Spec.mapCone c.op) :=
        isLimitOfPreserves Scheme.Spec hs.op
      refine IsLimit.ofIsoLimit hSpecLimit (Cone.ext (Iso.refl _) ?_)
      intro j'
      dsimp [c]
      simp
    · exact (HasRingHomProperty.Spec_iff (P := P)).mpr (hts j'.unop).1
    · exact ofObjectProperty_top_right_iff.mpr (AlgebraicGeometry.isAffine_Spec _)
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (hts j'.unop).2

/-- A morphism between affine schemes is `proAffine P` if and only if the induced map on global
sections lies in `ind (RingHom.toMorphismProperty @Q)`. -/
lemma iff_appTop (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] {f : X ⟶ Y} :
    proAffine P f ↔ MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q) f.appTop := by
  have h : Spec.map f.appTop = X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom := by
    rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
  rw [← Spec_iff P f.appTop, h,
    MorphismProperty.cancel_left_of_respectsIso (P := proAffine P),
    MorphismProperty.cancel_right_of_respectsIso (P := proAffine P)]

/-- Composition stability of `proAffine P` over an affine target whenever `ind Q` is stable
under composition (cancellation-free: applies to Regime 1 and Regime 2 properties alike). -/
lemma comp_of_isAffine_target (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q]
    [(MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)).IsStableUnderComposition]
    {X Y Z : Scheme.{u}} [IsAffine Z] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : proAffine P f) (hg : proAffine P g) :
    proAffine P (f ≫ g) := by
  have : IsAffine X := hf.isAffine
  have : IsAffine Y := hg.isAffine
  rw [iff_appTop P] at hf hg ⊢
  rw [Scheme.Hom.comp_appTop]
  exact (MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)).comp_mem _ _ hg hf

/-- `proAffine P` is stable under base change along any affine morphism whenever `P` is stable
under base change (cancellation-free). -/
instance isStableUnderBaseChangeAlong [P.IsStableUnderBaseChange]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    (proAffine P).IsStableUnderBaseChangeAlong f := by
  rw [proAffine]
  have : (P ⊓ ofObjectProperty (IsAffine ·) ⊤ :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChangeAlong f := by
    constructor
    intro Z W f' g' g h ⟨h₁, h₂⟩
    refine ⟨MorphismProperty.of_isPullback h h₁, ?_⟩
    have : IsAffine Z := h₂.left
    have : IsAffineHom f' := MorphismProperty.of_isPullback h.flip ‹_›
    rw [ofObjectProperty_top_right_iff]
    exact isAffine_of_isAffineHom f'
  infer_instance

/-- `(proAffine P).overObj S` is closed under cospan limits in `Over S` whenever `P` is stable
under base change and `proAffine P` is stable under composition. -/
instance closedUnderLimitsOfShape_walkingCospan [P.IsStableUnderBaseChange]
    [(proAffine P).IsStableUnderComposition] [(proAffine P).HasOfPostcompProperty (proAffine P)]
    {S : Scheme.{u}} :
    ((proAffine P).overObj (X := S)).IsClosedUnderLimitsOfShape WalkingCospan :=
  Over.closedUnderLimitsOfShape_walkingCospan_of_baseChangeAlong (P := proAffine P)
    fun h₁ h₂ _ ↦ by
      have : IsAffine _ := h₁.isAffine
      have : IsAffine _ := h₂.isAffine
      infer_instance

/-- Under right cancellation `[P.HasOfPostcompProperty P]`, the projection from a
`proAffine P` presentation to any of its stages is `proAffine P`. -/
lemma app_mem [P.HasOfPostcompProperty P]
    {J : Type u} [SmallCategory J] [IsCofiltered J]
    {D : J ⥤ Scheme.{u}} {S X : Scheme.{u}} {t : D ⟶ (Functor.const J).obj S}
    {s : (Functor.const J).obj X ⟶ D} (hs : IsLimit (Cone.mk X s))
    (ht : ∀ j, (P ⊓ ofObjectProperty (IsAffine ·) ⊤ :
      MorphismProperty Scheme.{u}) (t.app j)) (j₀ : J) :
    proAffine P (s.app j₀) := by
  refine MorphismProperty.pro_coneπ hs j₀ fun {i} u ↦ ⟨?_, ?_⟩
  · have h1 : D.map u ≫ t.app j₀ = t.app i := by simp
    exact MorphismProperty.of_postcomp (W := P) (W' := P) _ (t.app j₀)
      (ht j₀).1 (by rw [h1]; exact (ht i).1)
  · exact ofObjectProperty_top_right_iff.mpr (ofObjectProperty_top_right_iff.mp (ht i).2)

/-- Right cancellation for `proAffine P` when `P ≤ LocallyOfFinitePresentation`,
`P` cancels from the right, and `ind Q` cancels from the left. -/
lemma hasOfPostcompProperty (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] [P.HasOfPostcompProperty P]
    [(MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)).HasOfPrecompProperty
      (MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q))]
    (hLfp : P ≤ @LocallyOfFinitePresentation) :
    (proAffine P).HasOfPostcompProperty (proAffine P) where
  of_postcomp {X Y Z} f g hg hfg := by
    have hX : IsAffine X := hfg.isAffine
    have hY : IsAffine Y := hg.isAffine
    obtain ⟨J, _, _, D, t, s, hs, hts⟩ := hg
    obtain ⟨j₀⟩ : Nonempty J := IsCofiltered.nonempty
    have : IsAffine (D.obj j₀) := ofObjectProperty_top_right_iff.mp (hts j₀).1.2
    have hπ : proAffine P (s.app j₀) := app_mem hs (fun j ↦ (hts j).1) j₀
    have hfπ : proAffine P (f ≫ s.app j₀) := by
      obtain ⟨K, _, _, E, u, r, hr, hur⟩ := hfg
      have hAffE (k : K) : IsAffine (E.obj k) := ofObjectProperty_top_right_iff.mp (hur k).1.2
      have : ∀ {i j : K} (a : i ⟶ j), IsAffineHom (E.map a) := fun {i j} a ↦ by
        have := hAffE i; have := hAffE j; infer_instance
      have : ∀ k : K, CompactSpace (E.obj k) := fun k ↦ by
        have := hAffE k; infer_instance
      have : ∀ k : K, QuasiSeparatedSpace (E.obj k) := fun k ↦ by
        have := hAffE k; infer_instance
      have : LocallyOfFinitePresentation (t.app j₀) := hLfp _ (hts j₀).1.1
      have hcomm : (Cone.mk X r).π ≫ u =
          (Functor.const K).map ((f ≫ s.app j₀) ≫ t.app j₀) := by
        ext k
        dsimp
        rw [(hur k).2, Category.assoc, (hts j₀).2]
      obtain ⟨k₀, q, hq1, hq2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
        E u (t.app j₀) (Cone.mk X r) hr (f ≫ s.app j₀) hcomm
      refine ⟨Over k₀, inferInstance, inferInstance, CategoryTheory.Over.forget k₀ ⋙ E,
        { app l := E.map l.hom ≫ q
          naturality {l l'} a := by
            dsimp
            rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp,
              CategoryTheory.Over.w a] },
        ((Cone.mk X r).whisker (CategoryTheory.Over.forget k₀)).π,
        (Functor.Initial.isLimitWhiskerEquiv (CategoryTheory.Over.forget k₀)
          (Cone.mk X r)).symm hr,
        fun l ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
      · have h1 : (E.map l.hom ≫ q) ≫ t.app j₀ = u.app l.left := by
          rw [Category.assoc, hq2]
          simp
        exact MorphismProperty.of_postcomp (W := P) (W' := P) _ (t.app j₀)
          (hts j₀).1.1 (by rw [h1]; exact (hur l.left).1.1)
      · exact ofObjectProperty_top_right_iff.mpr (hAffE l.left)
      · change r.app l.left ≫ E.map l.hom ≫ q = f ≫ s.app j₀
        rw [← Category.assoc, show r.app l.left ≫ E.map l.hom = r.app k₀ from by
          simpa using (r.naturality l.hom).symm]
        exact hq1
    have : IsAffine (((Functor.const J).obj Y).obj j₀) := hY
    rw [iff_appTop P] at hπ hfπ ⊢
    rw [Scheme.Hom.comp_appTop] at hfπ
    exact MorphismProperty.of_precomp
      (W := MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q))
      (W' := MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q))
      (s.app j₀).appTop f.appTop hπ hfπ

/-- Composition stability of `proAffine P` over arbitrary targets when `P` is stable under
composition, `P` cancels from the right, and `ind Q` is stable under composition. -/
lemma isStableUnderComposition (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] [P.IsStableUnderComposition] [P.HasOfPostcompProperty P]
    [(MorphismProperty.ind.{u} (RingHom.toMorphismProperty @Q)).IsStableUnderComposition] :
    (proAffine P).IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg := by
    have hX : IsAffine X := hf.isAffine
    have hY : IsAffine Y := hg.isAffine
    obtain ⟨J, _, _, D, t, s, hs, hts⟩ := hg
    obtain ⟨j₀⟩ : Nonempty J := IsCofiltered.nonempty
    have : IsAffine (D.obj j₀) := ofObjectProperty_top_right_iff.mp (hts j₀).1.2
    have hπ : proAffine P (s.app j₀) := app_mem hs (fun j ↦ (hts j).1) j₀
    have hfπ : proAffine P (f ≫ s.app j₀) := comp_of_isAffine_target P hf hπ
    have hcomp := MorphismProperty.pro_comp_mem_of_mem hfπ (hts j₀).1
    rwa [Category.assoc, (hts j₀).2] at hcomp

end proAffine

end AlgebraicGeometry
