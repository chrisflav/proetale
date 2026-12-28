/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Algebra.WContractibleCover
import Proetale.Replete.Site
import Proetale.Topology.Comparison.Acyclicity

/-!
# Weakly contractible objects of the pro-étale site

An object `W` of the affine pro-étale site of a scheme `S` is *weakly contractible* if
every surjection onto `W` in the affine pro-étale site splits. We show:

- `AlgebraicGeometry.Scheme.AffineProEt.isWeaklyContractible_of_forall_exists_retraction`:
  if the ring of global sections of `W` is isomorphic to a ring `A` over which every
  faithfully flat ind-étale algebra splits, then `W` is weakly contractible.
- `AlgebraicGeometry.Scheme.AffineProEt.exists_isWeaklyContractible_cover`:
  every object of the affine pro-étale site admits a surjection from a weakly
  contractible object (BS, Proposition 4.2.8; blueprint `prop:proet-wc`). This follows
  directly from `HenselizationAlong.WContractibleCover` and
  `HenselizationAlong.WContractibleCover.exists_retraction`.
- `AlgebraicGeometry.Scheme.AffineProEt.surjective_app_of_epi`: an epimorphism of abelian
  sheaves on the pro-étale site is surjective on sections over weakly contractible
  objects (equivalently, `ℤ[W]` is projective).
- `AlgebraicGeometry.Scheme.AffineProEt.epi_of_forall_surjective_app`: conversely, a
  morphism of abelian sheaves which is surjective on sections over all weakly
  contractible objects is an epimorphism.
- `AlgebraicGeometry.Scheme.ProEt.enoughProjectives`: the category of abelian pro-étale
  sheaves has enough projectives (hence is replete and satisfies AB4* by
  `Proetale.Replete.WeaklyContractible`).
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

namespace AffineProEt

variable {S : Scheme.{u}}

/-- An object `W` of the affine pro-étale site is weakly contractible if every surjection
onto `W` in the affine pro-étale site splits. -/
def IsWeaklyContractible (W : S.AffineProEt) : Prop :=
  ∀ ⦃V : S.AffineProEt⦄ (q : V ⟶ W), Surjective q.left → ∃ s : W ⟶ V, s ≫ q = 𝟙 W

/-- If the ring of global sections of `W` is isomorphic to a ring `A` over which every
faithfully flat ind-étale algebra admits a retraction, then `W` is a weakly contractible
object of the affine pro-étale site. -/
theorem isWeaklyContractible_of_forall_exists_retraction {W : S.AffineProEt}
    (A : Type u) [CommRing A]
    (hretrA : ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.IndEtale A B]
      [Module.FaithfullyFlat A B], ∃ f : B →+* A, f.comp (algebraMap A B) = RingHom.id A)
    (e : Γ(W.left, ⊤) ≃+* A) :
    W.IsWeaklyContractible := by
  intro V q hq
  have hρInd : (q.left.appTop).hom.IndEtale :=
    proAffineEtale_iff_appTop.mp (proAffineEtale_hom q)
  have hρFlat : (q.left.appTop).hom.Flat := by
    let := (q.left.appTop).hom.toAlgebra
    have : Algebra.WeaklyEtale (Γ(W.left, ⊤)) (Γ(V.left, ⊤)) := hρInd.weaklyEtale
    exact inferInstanceAs (Module.Flat (Γ(W.left, ⊤)) (Γ(V.left, ⊤)))
  have hcomap : Function.Surjective (PrimeSpectrum.comap (q.left.appTop).hom) := by
    intro x
    obtain ⟨v, hv⟩ := hq.surj (W.left.isoSpec.inv.base x)
    have hv' : q.left.base v = W.left.isoSpec.inv.base x := hv
    refine ⟨V.left.isoSpec.hom.base v, ?_⟩
    have h1 : PrimeSpectrum.comap (q.left.appTop).hom (V.left.isoSpec.hom.base v) =
        (V.left.isoSpec.hom ≫ Spec.map q.left.appTop).base v := rfl
    have h2 : (V.left.isoSpec.hom ≫ Spec.map q.left.appTop).base v =
        (q.left ≫ W.left.isoSpec.hom).base v := by
      rw [Scheme.isoSpec_hom_naturality]
    have h3 : (q.left ≫ W.left.isoSpec.hom).base v =
        W.left.isoSpec.hom.base (q.left.base v) := rfl
    have h4 : W.left.isoSpec.hom.base (W.left.isoSpec.inv.base x) =
        (W.left.isoSpec.inv ≫ W.left.isoSpec.hom).base x := rfl
    have h5 : (W.left.isoSpec.inv ≫ W.left.isoSpec.hom).base x = x := by
      rw [Iso.inv_hom_id]
      simp
    rw [h1, h2, h3, hv', h4, h5]
  have hρFF : (q.left.appTop).hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hρFlat, hcomap⟩
  have hbij : Function.Bijective e.symm.toRingHom := e.symm.bijective
  have heInd : e.symm.toRingHom.IndEtale := by
    let := e.symm.toRingHom.toAlgebra
    have : Algebra.IsLocalIso A (Γ(W.left, ⊤)) := RingHom.IsLocalIso.of_bijective hbij
    exact inferInstanceAs (Algebra.IndEtale A (Γ(W.left, ⊤)))
  have heFF : e.symm.toRingHom.FaithfullyFlat := RingHom.FaithfullyFlat.of_bijective hbij
  have hσInd : ((q.left.appTop).hom.comp e.symm.toRingHom).IndEtale :=
    RingHom.IndEtale.comp hρInd heInd
  have hσFF : ((q.left.appTop).hom.comp e.symm.toRingHom).FaithfullyFlat :=
    RingHom.FaithfullyFlat.stableUnderComposition _ _ heFF hρFF
  let : Algebra A (Γ(V.left, ⊤)) := ((q.left.appTop).hom.comp e.symm.toRingHom).toAlgebra
  have : Algebra.IndEtale A (Γ(V.left, ⊤)) := hσInd
  have : Module.FaithfullyFlat A (Γ(V.left, ⊤)) := hσFF
  obtain ⟨f, hf⟩ := hretrA (Γ(V.left, ⊤) : Type u)
  have hf' : f.comp ((q.left.appTop).hom.comp e.symm.toRingHom) = RingHom.id A := hf
  have hretr : (e.symm.toRingHom.comp f).comp (q.left.appTop).hom =
      RingHom.id (Γ(W.left, ⊤)) := by
    ext x
    have h2 : ((q.left.appTop).hom.comp e.symm.toRingHom) (e x) = (q.left.appTop).hom x := by
      have h2a : e.symm.toRingHom (e x) = x := e.symm_apply_apply x
      calc ((q.left.appTop).hom.comp e.symm.toRingHom) (e x)
          = (q.left.appTop).hom (e.symm.toRingHom (e x)) := rfl
        _ = (q.left.appTop).hom x := by rw [h2a]
    have h1 : f (((q.left.appTop).hom.comp e.symm.toRingHom) (e x)) = e x :=
      RingHom.congr_fun hf' (e x)
    calc ((e.symm.toRingHom.comp f).comp (q.left.appTop).hom) x
        = e.symm.toRingHom (f ((q.left.appTop).hom x)) := rfl
      _ = e.symm.toRingHom (f (((q.left.appTop).hom.comp e.symm.toRingHom) (e x))) := by
          rw [h2]
      _ = e.symm.toRingHom (e x) := by rw [h1]
      _ = x := e.symm_apply_apply x
  have hgρ : q.left.appTop ≫ CommRingCat.ofHom (e.symm.toRingHom.comp f) =
      𝟙 (Γ(W.left, ⊤)) := by
    ext x
    exact RingHom.congr_fun hretr x
  have hqleft : q.left =
      V.left.isoSpec.hom ≫ Spec.map q.left.appTop ≫ W.left.isoSpec.inv := by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hs₀ : (W.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp f)) ≫
      V.left.isoSpec.inv) ≫ q.left = 𝟙 W.left := by
    rw [hqleft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp_assoc, hgρ, Spec.map_id, Category.id_comp, Iso.hom_inv_id]
  have hw : (W.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp f)) ≫
      V.left.isoSpec.inv) ≫ V.hom = W.hom := by
    rw [← MorphismProperty.Over.w q, ← Category.assoc, hs₀, Category.id_comp]
  refine ⟨MorphismProperty.Over.homMk
    (W.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp f)) ≫
      V.left.isoSpec.inv) hw trivial, ?_⟩
  apply MorphismProperty.Over.Hom.ext
  rw [MorphismProperty.Comma.comp_left]
  exact hs₀

/-- **The pro-étale site has enough weakly contractible objects** (BS, Proposition
4.2.8; blueprint `prop:proet-wc`, affine form): every object of the affine pro-étale
site of `S` admits a surjection from a weakly contractible object. -/
theorem exists_isWeaklyContractible_cover (U : S.AffineProEt) :
    ∃ (W : S.AffineProEt) (q : W ⟶ U), Surjective q.left ∧ W.IsWeaklyContractible := by
  let A' := HenselizationAlong.WContractibleCover (Γ(U.left, ⊤) : Type u)
  let φA : Γ(U.left, ⊤) ⟶ CommRingCat.of A' :=
    CommRingCat.ofHom (algebraMap (Γ(U.left, ⊤)) A')
  have hφA : φA.hom.IndEtale :=
    (RingHom.IndEtale.algebraMap_iff (R := (Γ(U.left, ⊤) : Type u)) A').mpr inferInstance
  let q₀ : Spec (CommRingCat.of A') ⟶ U.left := Spec.map φA ≫ U.left.isoSpec.inv
  have hq₀ : proAffineEtale q₀ :=
    (MorphismProperty.cancel_right_of_respectsIso _ _ _).mpr (proAffineEtale_Spec_iff.mpr hφA)
  let W : S.AffineProEt := mk (q₀ ≫ U.hom) (proAffineEtale.comp_mem _ _ hq₀ U.prop)
  let q : W ⟶ U := MorphismProperty.Over.homMk q₀ rfl trivial
  have hq₀surj : Function.Surjective q₀.base := by
    intro x
    obtain ⟨y, hy⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (B := A') (U.left.isoSpec.hom.base x)
    refine ⟨y, ?_⟩
    have h1 : q₀.base y = U.left.isoSpec.inv.base ((Spec.map φA).base y) := rfl
    have h2 : (Spec.map φA).base y =
        PrimeSpectrum.comap (algebraMap (Γ(U.left, ⊤)) A') y := rfl
    have h3 : U.left.isoSpec.inv.base (U.left.isoSpec.hom.base x) =
        (U.left.isoSpec.hom ≫ U.left.isoSpec.inv).base x := rfl
    have h4 : (U.left.isoSpec.hom ≫ U.left.isoSpec.inv).base x = x := by
      rw [Iso.hom_inv_id]
      simp
    rw [h1, h2, hy, h3, h4]
  exact ⟨W, q, ⟨hq₀surj⟩, isWeaklyContractible_of_forall_exists_retraction A'
    (fun B _ _ _ _ ↦ HenselizationAlong.WContractibleCover.exists_retraction _ B)
    ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv)⟩

variable (F : Sheaf (ProEt.topology S) Ab.{u + 1})

/-- Restriction to the pieces of a finite disjoint open decomposition is bijective on
sections of an abelian sheaf on the pro-étale site. -/
theorem bijective_sections_pi {W : S.AffineProEt}
    {ι : Type u} [Finite ι] (V : ι → S.AffineProEt) (j : ∀ k, V k ⟶ W)
    (hoi : ∀ k, IsOpenImmersion (j k).left)
    (hcov : ∀ x : W.left, ∃ k, x ∈ Set.range ((j k).left.base))
    (hdisj : Pairwise fun k l ↦ Disjoint (Set.range ((j k).left.base))
      (Set.range ((j l).left.base))) :
    Function.Bijective (fun (t : F.obj.obj (op ((AffineProEt.toProEt S).obj W))) k ↦
      F.obj.map ((AffineProEt.toProEt S).map (j k)).op t) := by
  have := isIso_sigmaDesc_freeAbelianSheafFunctor_map V j hoi hcov hdisj
  exact Sheaf.bijective_sections_pi_of_isIso_sigmaDesc.{u + 1}
    (fun k ↦ (AffineProEt.toProEt S).map (j k)) F

variable {F} {G : Sheaf (ProEt.topology S) Ab.{u + 1}}

/-- An epimorphism of abelian sheaves on the pro-étale site is surjective on sections
over weakly contractible objects. -/
theorem surjective_app_of_epi (φ : F ⟶ G) [Epi φ]
    {W : S.AffineProEt} (hW : W.IsWeaklyContractible) :
    Function.Surjective
      (ConcreteCategory.hom (φ.hom.app (op ((AffineProEt.toProEt S).obj W)))) := by
  refine Sheaf.surjective_app_of_epi_of_split.{u + 1} (fun R hR ↦ ?_) φ
  obtain ⟨W', q, ι, hfin, V, j, hq, hmem, hoi, hcov, hdisj⟩ :=
    exists_singleton_refinement W hR
  have := hfin
  obtain ⟨s, hs⟩ := hW q hq
  refine ⟨(AffineProEt.toProEt S).obj W', (AffineProEt.toProEt S).map q,
    (AffineProEt.toProEt S).map s, by rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id],
    ι, fun k ↦ (AffineProEt.toProEt S).obj (V k),
    fun k ↦ (AffineProEt.toProEt S).map (j k), inferInstance,
    isIso_sigmaDesc_freeAbelianSheafFunctor_map V j hoi hcov hdisj, fun k ↦ ?_⟩
  rw [← Functor.map_comp]
  exact hmem k

/-- The free abelian pro-étale sheaf `ℤ[W]` on a weakly contractible affine pro-étale
object `W` is projective. -/
lemma projective_freeAbelianSheaf_of_isWeaklyContractible {W : S.AffineProEt}
    (hW : W.IsWeaklyContractible) :
    Projective ((freeAbelianSheafFunctor.{u + 1} (ProEt.topology S)).obj
      ((AffineProEt.toProEt S).obj W)) :=
  (Sheaf.projective_freeAbelianSheaf_iff.{u + 1} _).mpr fun φ _ ↦ surjective_app_of_epi φ hW

/-- A morphism of abelian sheaves on the pro-étale site which is surjective on sections
over all weakly contractible objects is an epimorphism. -/
theorem epi_of_forall_surjective_app (φ : F ⟶ G)
    (h : ∀ (W : S.AffineProEt), W.IsWeaklyContractible →
      Function.Surjective
        (ConcreteCategory.hom (φ.hom.app (op ((AffineProEt.toProEt S).obj W))))) :
    Epi φ := by
  refine Sheaf.epi_of_forall_surjective_app.{u + 1} (AffineProEt.toProEt S)
    (fun X ↦ ∃ W : S.AffineProEt, W.IsWeaklyContractible ∧ (AffineProEt.toProEt S).obj W = X)
    (fun U ↦ ?_) φ ?_
  · obtain ⟨W, q, hq, hW⟩ := exists_isWeaklyContractible_cover U
    exact ⟨(AffineProEt.toProEt S).obj W, (AffineProEt.toProEt S).map q,
      generate_singleton_toProEt_map_mem q hq, W, hW, rfl⟩
  · rintro X ⟨W, hW, rfl⟩
    exact h W hW

end AffineProEt

namespace ProEt

/-- **The category of abelian pro-étale sheaves has enough projectives**, generated by
free abelian sheaves `ℤ[W]` on weakly contractible affine pro-étale objects `W`. -/
instance enoughProjectives {S : Scheme.{u}} :
    EnoughProjectives (Sheaf (ProEt.topology S) Ab.{u + 1}) := by
  have (ι : Type (u + 1)) :
      HasColimitsOfShape (Discrete ι) (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
    Sheaf.instHasColimitsOfShape
  refine Sheaf.enoughProjectives_of_coverDense.{u + 1} (AffineProEt.toProEt S)
    (fun X ↦ ∃ W : S.AffineProEt, W.IsWeaklyContractible ∧ (AffineProEt.toProEt S).obj W = X)
    (fun X ⟨W, hW, hWX⟩ ↦ hWX ▸ AffineProEt.projective_freeAbelianSheaf_of_isWeaklyContractible hW)
    (fun U ↦ ?_)
  obtain ⟨W, q, hq, hW⟩ := AffineProEt.exists_isWeaklyContractible_cover U
  exact ⟨(AffineProEt.toProEt S).obj W, (AffineProEt.toProEt S).map q,
    AffineProEt.generate_singleton_toProEt_map_mem q hq, W, hW, rfl⟩

end ProEt

end AlgebraicGeometry.Scheme
