/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.CategoryTheory.Sites.SheafCohomology.CechResolution
import Proetale.Topology.ProSite

/-!
# Cover refinement and free-sheaf coproducts for affine pro-`P` sites

For any pair of morphism properties `P, W : MorphismProperty Scheme.{u}` with
`proAffine P ≤ W` and `S : Scheme.{u}`, this file provides the geometric input to Cartan
acyclicity (`ProSite.subsingleton_ext_sheafPullback_injective`) on `(proAffine P).Over ⊤ S ⥤
W.Over ⊤ S` equipped with the quasi-compact `W`-topology:

- `AffinePro.exists_singleton_refinement`: every covering sieve of an affine pro-`P` object
  refines through a single surjective morphism `q : W ⟶ U₀` whose source decomposes into
  finitely many disjoint open affine pro-`P` pieces mapping into the sieve.
- `AffinePro.generate_singleton_changeProp_map_mem`: surjective morphisms in
  `(proAffine P).Over ⊤ S` generate covering sieves in `W.Over ⊤ S`.
- `AffinePro.generate_ofArrows_mem_qcTopology`: jointly surjective families of open
  immersions in `W.Over ⊤ S` generate covering sieves.
- `AffinePro.isIso_sigmaDesc_freeAbelianSheafFunctor_map`: the canonical map from the
  coproduct of the free abelian sheaves on finitely many disjoint open pieces covering `W`
  to the free abelian sheaf on `W` is an isomorphism.
-/

universe u

open CategoryTheory MorphismProperty Limits

namespace AlgebraicGeometry.Scheme.AffinePro

variable (P : MorphismProperty Scheme.{u}) (S : Scheme.{u})

/-- Every covering sieve of an affine pro-`P` object in the quasi-compact `W`-topology
contains a finite jointly surjective family factoring through a single surjection `q : X ⟶ U₀`
whose source decomposes into finitely many disjoint open pieces mapping into the sieve. -/
lemma exists_singleton_refinement
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q]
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
    (U₀ : (proAffine P).Over ⊤ S)
    {R : Sieve ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
      S hPW le_rfl).obj U₀)}
    (hR : R ∈ ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
      ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl).obj U₀)) :
    ∃ (X : (proAffine P).Over ⊤ S) (q : X ⟶ U₀) (ι : Type u) (_ : Finite ι)
      (V : ι → (proAffine P).Over ⊤ S) (j : ∀ k, V k ⟶ X),
      Surjective q.left ∧
      (∀ k, R.arrows ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W)
        (Q := ⊤) (Q' := ⊤) S hPW le_rfl).map (j k ≫ q))) ∧
      (∀ k, IsOpenImmersion (j k).left) ∧
      (∀ x : X.left, ∃ k, x ∈ Set.range ((j k).left.base)) ∧
      (Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
        (Set.range ((j l).left.base))) := by
  let ιW := MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hPW le_rfl
  let K := ((propQCPrecoverage W).comap
    (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
  have hR' : R.functorPullback ιW ∈ ιW.inducedTopology K U₀ :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense ιW K _).mpr
      (Functor.IsCoverDense.functorPullback_pushforward_covering (G := ιW) (K := K) ⟨R, hR⟩)
  obtain ⟨ι, _, V, f, hf, hsurj⟩ :=
    exists_finite_jointly_surjective_of_mem_topology P S hPW hR'
  obtain ⟨X, q, j, hq, hcomp, hoi, hcov, hdisj⟩ :=
    exists_surjective_factorization P S hpi V f hsurj
  refine ⟨X, q, ι, ‹_›, V, j, hq, fun k ↦ ?_, hoi, hcov, hdisj⟩
  rw [hcomp k]
  exact hf k

/-- A surjective morphism in `(proAffine P).Over ⊤ S` generates a covering sieve of the
quasi-compact `W`-topology on `W.Over ⊤ S`. -/
lemma generate_singleton_changeProp_map_mem
    [(proAffine P).HasOfPostcompProperty (proAffine P)]
    {W : MorphismProperty Scheme.{u}} (hPW : proAffine P ≤ W)
    {X U₀ : (proAffine P).Over ⊤ S} (q : X ⟶ U₀) (hq : Surjective q.left) :
    Sieve.generate (Presieve.singleton
      ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
        S hPW le_rfl).map q)) ∈
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
        ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
          S hPW le_rfl).obj U₀) := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  simp only [Precoverage.mem_comap_iff, Presieve.map_singleton, Functor.comp_obj,
    Over.forget_obj, Functor.comp_map, Comma.forget_map, Over.forget_map]
  have : Surjective q.left := hq
  have hqP : proAffine P q.left :=
    MorphismProperty.of_postcomp (W := proAffine P) (W' := proAffine P) _ U₀.hom U₀.prop
      (by simpa using X.prop)
  exact Scheme.Hom.singleton_mem_propQCPrecoverage (f := q.left) (hPW _ hqP)

/-- A jointly surjective family of open immersions in `W.Over ⊤ S` generates a covering sieve
for the quasi-compact `W`-topology (Regime-2-compatible). -/
lemma generate_ofArrows_mem_qcTopology
    {W : MorphismProperty Scheme.{u}} [W.ContainsIdentities] [IsZariskiLocalAtSource W]
    {X : W.Over ⊤ S} {κ : Type u} {V : κ → W.Over ⊤ S} (g : ∀ i, V i ⟶ X)
    (hoi : ∀ i, IsOpenImmersion (g i).left)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((g i).left.base)) :
    Sieve.generate (Presieve.ofArrows V g) ∈
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck X := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Functor.comp_obj,
    Over.forget_obj, Functor.comp_map, Comma.forget_map, Over.forget_map]
  apply zariskiPrecoverage_le_propQCPrecoverage
  rw [Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨hsurj, hoi⟩

/-- The canonical map from the coproduct of the free abelian sheaves on finitely many disjoint
open pieces covering `X` to the free abelian sheaf on `X` is an isomorphism in the quasi-compact
`W`-topology on `W.Over ⊤ S` (Regime-2-compatible). -/
lemma isIso_sigmaDesc_freeAbelianSheafFunctor_map
    {W : MorphismProperty Scheme.{u}} [W.ContainsIdentities] [IsZariskiLocalAtSource W]
    (hPW : proAffine P ≤ W) [HasPullbacks (W.Over ⊤ S)]
    [PreservesLimitsOfShape WalkingCospan
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)]
    [HasSheafify ((propQCPrecoverage W).comap
      (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
      Ab.{u + 1}]
    [GrothendieckTopology.WEqualsLocallyBijective
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
      (Type (u + 1))]
    [GrothendieckTopology.WEqualsLocallyBijective
      ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
      Ab.{u + 1}]
    {X : (proAffine P).Over ⊤ S} {ι : Type u}
    [HasColimitsOfShape (Discrete ι)
      (Sheaf ((propQCPrecoverage W).comap
        (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
        Ab.{u + 1})]
    (V : ι → (proAffine P).Over ⊤ S) (j : ∀ k, V k ⟶ X)
    (hoi : ∀ k, IsOpenImmersion (j k).left)
    (hcov : ∀ x : X.left, ∃ k, x ∈ Set.range ((j k).left.base))
    (hdisj : Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
      (Set.range ((j l).left.base))) :
    IsIso (Sigma.desc fun k ↦
      (freeAbelianSheafFunctor.{u + 1}
        ((propQCPrecoverage W).comap
          (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck).map
        ((MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
          S hPW le_rfl).map (j k))) := by
  let K := ((propQCPrecoverage W).comap
    (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck
  let ιW := MorphismProperty.Over.changeProp (P := proAffine P) (P' := W) (Q := ⊤) (Q' := ⊤)
    S hPW le_rfl
  refine Sheaf.isIso_sigmaDesc_freeAbelianSheafFunctor_map.{u + 1} (J := K)
    (fun k ↦ ιW.map (j k)) (fun k ↦ ?_) (fun T s ↦ ?_)
    (fun k₁ k₂ hk T z₁ z₂ heq ↦ ?_)
  · have hm : Mono (j k).left := inferInstance
    exact Functor.mono_of_mono_map
      (F := MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S) hm
  · have hpboi : ∀ k, IsOpenImmersion (pullback.fst s (ιW.map (j k))).left := fun k ↦
      MorphismProperty.of_isPullback
        (((IsPullback.of_hasPullback s (ιW.map (j k))).flip).map
          (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)) (hoi k)
    have hpbsurj : ∀ x : T.left, ∃ k, x ∈ Set.range
        ((pullback.fst s (ιW.map (j k))).left.base) := fun x ↦ by
      obtain ⟨k, v, hv⟩ := hcov (s.left.base x)
      obtain ⟨pt, hp₁, -⟩ := exists_left_base_preimage_of_isPullback
        (W := W) (f := s) (g := ιW.map (j k))
        ((IsPullback.of_hasPullback s (ιW.map (j k))).map
          (MorphismProperty.Over.forget W ⊤ S ⋙ CategoryTheory.Over.forget S)) x v
        (show s.left.base x = (ιW.map (j k)).left.base v from hv.symm)
      exact ⟨k, pt, hp₁⟩
    refine ⟨_, generate_ofArrows_mem_qcTopology S
        (fun k ↦ pullback.fst s (ιW.map (j k))) hpboi hpbsurj, ?_⟩
    rintro T' h ⟨Z, h', l, ⟨k⟩, rfl⟩
    exact ⟨k, h' ≫ pullback.snd s (ιW.map (j k)), by
      rw [Category.assoc, Category.assoc, ← pullback.condition]⟩
  · have : IsEmpty T.left := ⟨fun t ↦ by
      have h1 : (j k₁).left.base (z₁.left.base t) = (j k₂).left.base (z₂.left.base t) :=
        congrArg (fun (m : T ⟶ ιW.obj X) ↦ m.left.base t) heq
      exact Set.disjoint_left.mp (hdisj hk) ⟨_, rfl⟩ ⟨_, h1.symm⟩⟩
    rw [← Sieve.generate_bot]
    refine Precoverage.generate_mem_toGrothendieck ?_
    simp [Precoverage.mem_comap_iff, bot_mem_propQCPrecoverage]

end AlgebraicGeometry.Scheme.AffinePro
