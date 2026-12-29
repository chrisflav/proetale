/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Pro.CohomologyComparison
import Proetale.Topology.Comparison.Affine

/-!
# Acyclicity of pullbacks of injective sheaves on affine pro-étale objects

For an injective abelian sheaf `I` on the small étale site of a scheme `S`, the pullback
`ν^*I` to the pro-étale site has vanishing higher cohomology on every affine pro-étale
object ([BS15, proof of Corollary 5.1.6]).

This file supplies the geometric cover-refinement input (every pro-étale covering sieve of an
affine pro-étale object refines through a single affine pro-étale surjection decomposing into
finitely many disjoint opens whose free abelian sheaves sum to `ℤ[W]`) and instantiates
`CategoryTheory.ProSite.subsingleton_ext_sheafPullback_injective`.
-/

universe u

open CategoryTheory Limits Opposite Abelian

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

namespace AffineProEt

/-- Every covering sieve of an affine pro-étale object contains a finite jointly
surjective family which factors through a single surjective morphism `q : W ⟶ U₀` whose
source decomposes into finitely many disjoint open pieces mapping into the sieve. -/
lemma exists_singleton_refinement (U₀ : S.AffineProEt)
    {R : Sieve ((AffineProEt.toProEt S).obj U₀)}
    (hR : R ∈ ProEt.topology S ((AffineProEt.toProEt S).obj U₀)) :
    ∃ (W : S.AffineProEt) (q : W ⟶ U₀) (ι : Type u) (_ : Finite ι)
      (V : ι → S.AffineProEt) (j : ∀ k, V k ⟶ W),
      Surjective q.left ∧
      (∀ k, R.arrows ((AffineProEt.toProEt S).map (j k ≫ q))) ∧
      (∀ k, IsOpenImmersion (j k).left) ∧
      (∀ x : W.left, ∃ k, x ∈ Set.range ((j k).left.base)) ∧
      (Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
        (Set.range ((j l).left.base))) := by
  have hR' : R.functorPullback (AffineProEt.toProEt S) ∈ AffineProEt.topology S U₀ :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense (AffineProEt.toProEt S)
      (ProEt.topology S) _).mpr
      (Functor.IsCoverDense.functorPullback_pushforward_covering
        (G := AffineProEt.toProEt S) (K := ProEt.topology S) ⟨R, hR⟩)
  obtain ⟨ι, _, V, f, hf, hsurj⟩ := exists_finite_jointly_surjective_of_mem_topology hR'
  obtain ⟨W, q, j, hq, hcomp, hoi, hcov, hdisj⟩ :=
    exists_surjective_factorization V f hsurj
  refine ⟨W, q, ι, ‹_›, V, j, hq, fun k ↦ ?_, hoi, hcov, hdisj⟩
  rw [hcomp k]
  exact hf k

/-- A surjective morphism in the affine pro-étale site generates a covering sieve of the
pro-étale topology. -/
lemma generate_singleton_toProEt_map_mem {W U₀ : S.AffineProEt} (q : W ⟶ U₀)
    (hq : Surjective q.left) :
    Sieve.generate (Presieve.singleton ((AffineProEt.toProEt S).map q)) ∈
      ProEt.topology S ((AffineProEt.toProEt S).obj U₀) := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  simp only [ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_singleton,
    AffineProEt.toProEt_map, Functor.comp_obj, Over.forget_obj,
    Functor.comp_map, ProEt.forget_map, Over.forget_map]
  have : Surjective q.left := hq
  exact Scheme.Hom.singleton_mem_propQCPrecoverage (f := q.left) inferInstance

/-- A jointly surjective family of open immersions in the pro-étale site generates a
covering sieve for the pro-étale topology. -/
lemma _root_.AlgebraicGeometry.Scheme.ProEt.generate_ofArrows_mem_topology
    {X : S.ProEt} {κ : Type u} {V : κ → S.ProEt} (g : ∀ i, V i ⟶ X)
    (hoi : ∀ i, IsOpenImmersion (g i).left)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((g i).left.base)) :
    Sieve.generate (Presieve.ofArrows V g) ∈ ProEt.topology S X := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  simp only [ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    Functor.comp_obj, Over.forget_obj, Functor.comp_map,
    ProEt.forget_map, Over.forget_map]
  apply zariskiPrecoverage_le_propQCPrecoverage
  rw [Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨hsurj, hoi⟩

/-- Coproducts of abelian sheaves on the pro-étale site indexed by a `u`-small type. -/
instance (ι : Type u) :
    HasColimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  Sheaf.instHasColimitsOfShape

/-- Finite biproducts of abelian sheaves on the pro-étale site. -/
instance : HasFiniteBiproducts (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  Abelian.hasFiniteBiproducts

instance (ι : Type u) [Finite ι] :
    HasBiproductsOfShape ι (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  hasBiproductsOfShape_finite (Sheaf (ProEt.topology S) Ab.{u + 1})

/-- The canonical map from the coproduct of the free abelian sheaves on finitely many
disjoint open pieces covering `W` to the free abelian sheaf on `W` is an isomorphism:
the corresponding map of presheaves of types is locally bijective. -/
lemma isIso_sigmaDesc_freeAbelianSheafFunctor_map {W : S.AffineProEt}
    {ι : Type u} (V : ι → S.AffineProEt) (j : ∀ k, V k ⟶ W)
    (hoi : ∀ k, IsOpenImmersion (j k).left)
    (hcov : ∀ x : W.left, ∃ k, x ∈ Set.range ((j k).left.base))
    (hdisj : Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
      (Set.range ((j l).left.base))) :
    IsIso (Sigma.desc fun k ↦ (freeAbelianSheafFunctor.{u + 1} (ProEt.topology S)).map
      ((AffineProEt.toProEt S).map (j k))) := by
  refine Sheaf.isIso_sigmaDesc_freeAbelianSheafFunctor_map.{u + 1} (J := ProEt.topology S)
    (fun k ↦ (AffineProEt.toProEt S).map (j k)) (fun k ↦ ?_) (fun T s ↦ ?_)
    (fun k₁ k₂ hk T z₁ z₂ heq ↦ ?_)
  · have hm : Mono (j k).left := inferInstance
    exact Functor.mono_of_mono_map (F := ProEt.forget S ⋙ Over.forget S) hm
  · have hpboi : ∀ k, IsOpenImmersion
        (pullback.fst s ((AffineProEt.toProEt S).map (j k))).left := fun k ↦
      MorphismProperty.of_isPullback
        (((IsPullback.of_hasPullback s ((AffineProEt.toProEt S).map (j k))).flip).map
          (ProEt.forget S ⋙ Over.forget S)) (hoi k)
    have hpbsurj : ∀ x : T.left, ∃ k, x ∈ Set.range
        ((pullback.fst s ((AffineProEt.toProEt S).map (j k))).left.base) := fun x ↦ by
      obtain ⟨k, v, hv⟩ := hcov (s.left.base x)
      obtain ⟨pt, hp₁, -⟩ := ProEt.exists_left_base_preimage
        (IsPullback.of_hasPullback s ((AffineProEt.toProEt S).map (j k))) x v hv.symm
      exact ⟨k, pt, hp₁⟩
    refine ⟨_, ProEt.generate_ofArrows_mem_topology
        (fun k ↦ pullback.fst s ((AffineProEt.toProEt S).map (j k))) hpboi hpbsurj, ?_⟩
    rintro T' h ⟨Z, h', l, ⟨k⟩, rfl⟩
    exact ⟨k, h' ≫ pullback.snd s ((AffineProEt.toProEt S).map (j k)), by
      rw [Category.assoc, Category.assoc, ← pullback.condition]⟩
  · have : IsEmpty T.left := ⟨fun t ↦ by
      have h1 : (j k₁).left.base (z₁.left.base t) = (j k₂).left.base (z₂.left.base t) :=
        congrArg (fun (m : T ⟶ (AffineProEt.toProEt S).obj W) ↦ m.left.base t) heq
      exact Set.disjoint_left.mp (hdisj hk) ⟨_, rfl⟩ ⟨_, h1.symm⟩⟩
    exact ProEt.bot_mem_topology T

end AffineProEt

variable (S)

/-- For an injective abelian sheaf `I` on the small étale site, the pullback `ν^*I` to the
pro-étale site has no higher cohomology on affine pro-étale objects. -/
theorem ProEt.subsingleton_ext_sheafPullback_injective
    (I : Sheaf S.smallEtaleTopology Ab.{u + 1}) (hI : Injective I)
    (U : S.AffineProEt) (n : ℕ) :
    Subsingleton (Ext
      ((freeAbelianSheafFunctor.{u + 1} (ProEt.topology S)).obj ((AffineProEt.toProEt S).obj U))
      ((ProEt.sheafPullback S Ab.{u + 1}).obj I) (n + 1)) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget Ab.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  refine ProSite.subsingleton_ext_sheafPullback_injective.{u + 1, u + 1, u, u}
    (AffineEtale.toAffineProEt S) (AffineEtale.Spec S) (AffineProEt.toProEt S) (toProEtale S)
    (AffineEtale.toAffineProEtCompToProEtIso S) (AffineProEt.topology S) S.smallEtaleTopology
    (ProEt.topology S)
    (fun G ↦ isSheaf_lan_toProEtale S G.obj G.property)
    (fun G ↦ ProEt.preservesRelativeFilteredColimits_lan_toProEtale S G.obj)
    (fun U₀ R hR ↦ ?_) I hI U n
  obtain ⟨W, q, ι, hfin, V, j, hq, hmem, hoi, hcov, hdisj⟩ :=
    AffineProEt.exists_singleton_refinement U₀ hR
  exact ⟨W, q, ι, hfin, fun k ↦ (AffineProEt.toProEt S).obj (V k),
    fun k ↦ (AffineProEt.toProEt S).map (j k), inferInstance, inferInstance,
    AffineProEt.generate_singleton_toProEt_map_mem q hq,
    fun k ↦ by rw [← Functor.map_comp]; exact hmem k,
    AffineProEt.isIso_sigmaDesc_freeAbelianSheafFunctor_map V j hoi hcov hdisj⟩

end AlgebraicGeometry.Scheme
