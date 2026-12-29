/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Proetale.Algebra.IndEtale
import Proetale.Algebra.IndWeaklyEtale
import Proetale.Morphisms.ProAffine
import Proetale.Morphisms.WeaklyEtale

/-!
# Pro-affine-étale morphisms

In this file we specialize `AlgebraicGeometry.proAffine` to `P = @Etale`, obtaining
`proAffineEtale` (morphisms of the form `lim Xᵢ ⟶ S` where each `Xᵢ` is absolutely affine
and étale over `S`), its equivalence with `RingHom.IndEtale` on affine schemes, and the
inclusion `proAffineEtale ≤ @WeaklyEtale`.
-/

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

/-- The property of morphisms of schemes of the form `lim Xᵢ ⟶ S` where each `Xᵢ` is
absolutely affine and étale over `S`. -/
abbrev proAffineEtale : MorphismProperty Scheme.{u} :=
  proAffine @Etale

lemma proAffineEtale.of_isAffine {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y) [Etale f] :
    proAffineEtale f :=
  proAffine.of_isAffine f ‹_›

/-- The domain of a pro-affine étale morphism is affine. -/
lemma proAffineEtale.isAffine {X S : Scheme.{u}} {f : X ⟶ S} (hf : proAffineEtale f) :
    IsAffine X :=
  proAffine.isAffine hf

/-- A morphism `Spec.map f` between affine schemes is pro-affine étale if and only
if `f` is ind-étale. -/
lemma proAffineEtale_Spec_iff {R S : CommRingCat.{u}} {f : R ⟶ S} :
    proAffineEtale (Spec.map f) ↔ f.hom.IndEtale := by
  rw [proAffineEtale, proAffine.Spec_iff (P := @Etale) f, RingHom.IndEtale.iff_ind_etale]
  rfl

/-- A morphism between affine schemes is pro-affine étale if and only if the induced map
on global sections is ind-étale. -/
lemma proAffineEtale_iff_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] {f : X ⟶ Y} :
    proAffineEtale f ↔ f.appTop.hom.IndEtale := by
  rw [proAffineEtale, proAffine.iff_appTop (P := @Etale), RingHom.IndEtale.iff_ind_etale]
  rfl

/-- Cancellation for ind-étale ring maps: if `f : R →+* S` and `g ∘ f : R →+* T` are
ind-étale, then so is `g : S →+* T`. -/
lemma _root_.RingHom.IndEtale.of_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hf : f.IndEtale) (hgf : (g.comp f).IndEtale) :
    g.IndEtale := by
  have : (MorphismProperty.ind.{u} CommRingCat.etale.{u}).HasOfPrecompProperty
      (MorphismProperty.ind.{u} CommRingCat.etale.{u}) :=
    MorphismProperty.ind_hasOfPrecompProperty_ind CommRingCat.etale_le_isFinitelyPresentable.{u}
  rw [RingHom.IndEtale.iff_ind_etale] at hf hgf ⊢
  rw [CommRingCat.ofHom_comp] at hgf
  exact MorphismProperty.of_precomp (W := MorphismProperty.ind.{u} CommRingCat.etale.{u})
    (W' := MorphismProperty.ind.{u} CommRingCat.etale.{u})
    (CommRingCat.ofHom f) (CommRingCat.ofHom g) hf hgf

/-- The projection from a pro-affine-étale presentation to any of its stages is
pro-affine-étale. -/
lemma proAffineEtale.app_mem {J : Type u} [SmallCategory J] [IsCofiltered J]
    {D : J ⥤ Scheme.{u}} {S X : Scheme.{u}} {t : D ⟶ (Functor.const J).obj S}
    {s : (Functor.const J).obj X ⟶ D} (hs : IsLimit (Cone.mk X s))
    (ht : ∀ j, (@Etale ⊓ ofObjectProperty (IsAffine ·) ⊤ :
      MorphismProperty Scheme.{u}) (t.app j)) (j₀ : J) :
    proAffineEtale (s.app j₀) :=
  proAffine.app_mem hs ht j₀

/-- A pro-affine-étale morphism into an affine scheme is weakly étale. -/
lemma proAffineEtale.weaklyEtale {X Y : Scheme.{u}} [IsAffine Y] {f : X ⟶ Y}
    (hf : proAffineEtale f) : WeaklyEtale f := by
  have : IsAffine X := hf.isAffine
  rw [proAffineEtale_iff_appTop] at hf
  rw [HasRingHomProperty.iff_of_isAffine (P := @WeaklyEtale) (Q := RingHom.WeaklyEtale)]
  exact hf.weaklyEtale

/-- Every pro-affine étale morphism is weakly étale. -/
lemma proAffineEtale_le_weaklyEtale : proAffineEtale ≤ @WeaklyEtale := by
  intro X S f hf
  have hX : IsAffine X := hf.isAffine
  obtain ⟨J, _, _, D, t, s, hs, hts⟩ := hf
  obtain ⟨j₀⟩ : Nonempty J := IsCofiltered.nonempty
  have : IsAffine (D.obj j₀) := ofObjectProperty_top_right_iff.mp (hts j₀).1.2
  have : Etale (t.app j₀) := (hts j₀).1.1
  have : WeaklyEtale (s.app j₀) :=
    (proAffineEtale.app_mem hs (fun j ↦ (hts j).1) j₀).weaklyEtale
  rw [← (hts j₀).2]
  infer_instance

instance : proAffineEtale.{u}.HasOfPostcompProperty proAffineEtale.{u} :=
  haveI : (MorphismProperty.ind.{u}
      (RingHom.toMorphismProperty @RingHom.Etale)).HasOfPrecompProperty
      (MorphismProperty.ind.{u} (RingHom.toMorphismProperty @RingHom.Etale)) :=
    MorphismProperty.ind_hasOfPrecompProperty_ind.{u} (P := CommRingCat.etale.{u})
      CommRingCat.etale_le_isFinitelyPresentable.{u}
  proAffine.hasOfPostcompProperty @Etale fun _ _ _ _ ↦ inferInstance

instance : proAffineEtale.{u}.IsStableUnderComposition :=
  haveI : (MorphismProperty.ind.{u}
      (RingHom.toMorphismProperty @RingHom.Etale)).IsStableUnderComposition :=
    inferInstanceAs ((MorphismProperty.ind.{u} CommRingCat.etale.{u}).IsStableUnderComposition)
  proAffine.isStableUnderComposition @Etale

end AlgebraicGeometry
