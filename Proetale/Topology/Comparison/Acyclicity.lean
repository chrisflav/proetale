/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Pro.CohomologyComparison
import Proetale.Topology.Comparison.Affine
import Proetale.Topology.ProSiteAcyclicity

/-!
# Acyclicity of pullbacks of injective sheaves on affine pro-étale objects

For an injective abelian sheaf `I` on the small étale site of a scheme `S`, the pullback
`ν^*I` to the pro-étale site has vanishing higher cohomology on every affine pro-étale
object ([BS15, proof of Corollary 5.1.6]).

This file specializes the general `AffinePro` cover-refinement and free-sheaf coproduct
results (`Proetale/Topology/ProSiteAcyclicity.lean`) to `P = @Etale` and `W = @WeaklyEtale`,
and instantiates `CategoryTheory.ProSite.subsingleton_ext_sheafPullback_injective`.
-/

universe u

open CategoryTheory Limits Opposite Abelian

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

namespace AffineProEt

private lemma indEtale_pi {R : Type u} [CommRing R] {I : Type u} [Finite I]
    (A : I → Type u) [∀ i, CommRing (A i)] (f : ∀ i, R →+* A i)
    (hf : ∀ i, MorphismProperty.ind.{u} (RingHom.toMorphismProperty @RingHom.Etale)
      (CommRingCat.ofHom (f i))) :
    MorphismProperty.ind.{u} (RingHom.toMorphismProperty @RingHom.Etale)
      (CommRingCat.ofHom (RingHom.pi f)) :=
  (RingHom.IndEtale.iff_ind_etale (RingHom.pi f)).mp <|
    RingHom.IndEtale.pi f fun i ↦ (RingHom.IndEtale.iff_ind_etale (f i)).mpr (hf i)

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
  have : (MorphismProperty.Over.changeProp (P := proAffine @Etale) (P' := @WeaklyEtale)
      (Q := ⊤) (Q' := ⊤) S proAffineEtale_le_weaklyEtale le_rfl).IsCoverDense
      ((propQCPrecoverage @WeaklyEtale).comap
        (MorphismProperty.Over.forget @WeaklyEtale ⊤ S ⋙
          CategoryTheory.Over.forget S)).toGrothendieck :=
    isCoverDense_toProEt
  exact AffinePro.exists_singleton_refinement @Etale S indEtale_pi
    proAffineEtale_le_weaklyEtale U₀ hR

/-- A surjective morphism in the affine pro-étale site generates a covering sieve of the
pro-étale topology. -/
lemma generate_singleton_toProEt_map_mem {W U₀ : S.AffineProEt} (q : W ⟶ U₀)
    (hq : Surjective q.left) :
    Sieve.generate (Presieve.singleton ((AffineProEt.toProEt S).map q)) ∈
      ProEt.topology S ((AffineProEt.toProEt S).obj U₀) :=
  AffinePro.generate_singleton_changeProp_map_mem @Etale S proAffineEtale_le_weaklyEtale q hq

/-- A jointly surjective family of open immersions in the pro-étale site generates a
covering sieve for the pro-étale topology. -/
lemma _root_.AlgebraicGeometry.Scheme.ProEt.generate_ofArrows_mem_topology
    {X : S.ProEt} {κ : Type u} {V : κ → S.ProEt} (g : ∀ i, V i ⟶ X)
    (hoi : ∀ i, IsOpenImmersion (g i).left)
    (hsurj : ∀ x : X.left, ∃ i, x ∈ Set.range ((g i).left.base)) :
    Sieve.generate (Presieve.ofArrows V g) ∈ ProEt.topology S X :=
  AffinePro.generate_ofArrows_mem_qcTopology S g hoi hsurj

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
disjoint open pieces covering `W` to the free abelian sheaf on `W` is an isomorphism. -/
lemma isIso_sigmaDesc_freeAbelianSheafFunctor_map {W : S.AffineProEt}
    {ι : Type u} (V : ι → S.AffineProEt) (j : ∀ k, V k ⟶ W)
    (hoi : ∀ k, IsOpenImmersion (j k).left)
    (hcov : ∀ x : W.left, ∃ k, x ∈ Set.range ((j k).left.base))
    (hdisj : Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
      (Set.range ((j l).left.base))) :
    IsIso (Sigma.desc fun k ↦ (freeAbelianSheafFunctor.{u + 1} (ProEt.topology S)).map
      ((AffineProEt.toProEt S).map (j k))) := by
  have : HasColimitsOfShape (Discrete ι)
      (Sheaf ((propQCPrecoverage @WeaklyEtale).comap
        (MorphismProperty.Over.forget @WeaklyEtale ⊤ S ⋙ Over.forget S)).toGrothendieck
        Ab.{u + 1}) :=
    inferInstanceAs (HasColimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}))
  exact AffinePro.isIso_sigmaDesc_freeAbelianSheafFunctor_map @Etale S
    proAffineEtale_le_weaklyEtale V j hoi hcov hdisj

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
