/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RingHomProperties
import Mathlib.RingTheory.Smooth.Fiber
import Proetale.Mathlib.RingTheory.Ideal.Pure

/-!
# Weakly étale algebras

Additional lemmas on weakly étale algebras and `RingHom.WeaklyEtale`.
-/

open TensorProduct

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The multiplication map `S ⊗[R] S → S` is flat iff the kernel of the multiplication map
(i.e. `KaehlerDifferential.ideal R S`) is a pure ideal in `S ⊗[R] S`. -/
lemma flat_lmul'_iff_kaehlerDifferential_ideal_pure :
    (TensorProduct.lmul' (S := S) R).toRingHom.Flat ↔ (KaehlerDifferential.ideal R S).Pure :=
  RingHom.flat_iff_pure_ker_of_surjective (fun x ↦ ⟨1 ⊗ₜ x, by simp⟩)

lemma FormallyUnramified.of_flat_lmul' (h : (TensorProduct.lmul' (S := S) R).Flat) :
    FormallyUnramified R S := by
  have hp : (KaehlerDifferential.ideal R S).Pure :=
    flat_lmul'_iff_kaehlerDifferential_ideal_pure.mp h
  rw [formallyUnramified_iff]
  exact (Ideal.cotangent_subsingleton_iff _).mpr (Ideal.isIdempotentElem_of_pure _)

namespace WeaklyEtale

instance (priority := low) [WeaklyEtale R S] : FormallyUnramified R S :=
  .of_flat_lmul' (flat_lmul' R S)

instance (priority := low) [WeaklyEtale R S] [FinitePresentation R S] : Etale R S :=
  .of_formallyUnramified_of_flat

end WeaklyEtale

end Algebra

namespace RingHom

@[algebraize]
def WeaklyEtale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.WeaklyEtale R S

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

lemma weaklyEtale_algebraMap_iff [Algebra R S] :
    (algebraMap R S).WeaklyEtale ↔ Algebra.WeaklyEtale R S := by
  rw [WeaklyEtale, toAlgebra_algebraMap]

/-- A weakly étale ring map is formally unramified. -/
lemma WeaklyEtale.formallyUnramified {f : R →+* S} (hf : f.WeaklyEtale) :
    f.FormallyUnramified := by
  algebraize [f]
  have : Algebra.WeaklyEtale R S := hf
  exact (inferInstance : Algebra.FormallyUnramified R S)

variable {f} in
lemma WeaklyEtale.comp {T : Type*} [CommRing T] {g : S →+* T} (hf : f.WeaklyEtale)
    (hg : g.WeaklyEtale) :
    (g.comp f).WeaklyEtale := by
  algebraize [f, g, g.comp f]
  exact .trans _ S _

lemma WeaklyEtale.of_bijective {f : R →+* S} (hf : Function.Bijective f) :
    f.WeaklyEtale := by
  algebraize [f]
  have : Algebra.Etale R S := Algebra.Etale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId R S) hf)
  exact (inferInstance : Algebra.WeaklyEtale R S)

lemma WeaklyEtale.stableUnderComposition : StableUnderComposition WeaklyEtale :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hf.comp hg

lemma WeaklyEtale.respectsIso : RespectsIso WeaklyEtale :=
  WeaklyEtale.stableUnderComposition.respectsIso fun e ↦ WeaklyEtale.of_bijective e.bijective

lemma WeaklyEtale.isStableUnderBaseChange : IsStableUnderBaseChange WeaklyEtale := by
  refine IsStableUnderBaseChange.mk WeaklyEtale.respectsIso ?_
  intro R S T _ _ _ _ _ hRT
  rw [weaklyEtale_algebraMap_iff] at hRT ⊢
  infer_instance

end RingHom

namespace CategoryTheory.MorphismProperty

/-- The `MorphismProperty` on `CommRingCat` associated to `RingHom.WeaklyEtale` respects
isomorphisms. -/
instance weaklyEtale_respectsIso :
    (RingHom.toMorphismProperty RingHom.WeaklyEtale).RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.WeaklyEtale.respectsIso

/-- The `MorphismProperty` on `CommRingCat` associated to `RingHom.WeaklyEtale` is stable
under composition. -/
instance weaklyEtale_isStableUnderComposition :
    (RingHom.toMorphismProperty RingHom.WeaklyEtale).IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

/-- The `MorphismProperty` on `CommRingCat` associated to `RingHom.WeaklyEtale` is stable
under cobase change. -/
instance weaklyEtale_isStableUnderCobaseChange :
    (RingHom.toMorphismProperty RingHom.WeaklyEtale).IsStableUnderCobaseChange := by
  rw [RingHom.isStableUnderCobaseChange_toMorphismProperty_iff]
  exact RingHom.WeaklyEtale.isStableUnderBaseChange

end CategoryTheory.MorphismProperty
