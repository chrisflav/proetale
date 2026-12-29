/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.Coproduct
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Proetale.Mathlib.CategoryTheory.Sites.SheafCohomology.Cartan
import Proetale.Pro.CechColimit

/-!
# Abstract Cartan acyclicity and cohomology comparison for pro-sites

This file proves two general site-level comparison theorems:

1. **`CategoryTheory.ProSite.subsingleton_ext_sheafPullback_injective`** (Cartan acyclicity on
   a pro-site): in a pro-site square with `[Functor.IsPro i]`, if every `K`-covering sieve of
   `ι_D.obj U₀` refines through a morphism `q : W ⟶ U₀` in `D₀` (generating a `K`-covering
   sieve) together with a finite family `j k : V k ⟶ ι_D.obj W` factoring through the sieve
   whose free abelian sheaves sum isomorphically to `ℤ[ι_D.obj W]`, then `u^* I` is acyclic on
   every `ι_D.obj U₀` for every injective `J`-sheaf `I`.

2. **`CategoryTheory.Site.mapExt_bijective_sheafPullback`** and
   **`CategoryTheory.Site.sheafHAddEquiv`** (abstract Bhatt–Scholze, Corollaries 5.1.6 and
   5.1.8): for any continuous functor `u : C ⥤ D` whose sheaf pullback `u^*` is exact and
   fully faithful, and any cover-dense subsite `ι_C : C₀ ⥤ C` whose objects are `u^* I`-acyclic
   for every injective `J`-sheaf `I`, `u^*` induces bijections on all `Ext`-groups (and on all
   sheaf cohomology groups when `u^*` preserves the constant sheaf `ℤ`).

Both theorems are completely independent of `Scheme`, `Etale`, or cancellation
(`HasOfPrecompProperty`), so they apply uniformly to both Regime 1 (pro-Zariski, pro-étale)
and Regime 2 (pro-smooth, pro-syntomic, pro-fppf) sites.
-/

universe wExt w' w t v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

open CategoryTheory Limits Opposite Abelian

open scoped Simplicial

namespace CategoryTheory

namespace ProSite

variable {C₀ : Type u₀} [Category.{v₀} C₀] {D₀ : Type u₁} [Category.{v₁} D₀]
variable {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]
variable (i : C₀ ⥤ D₀) (ι_C : C₀ ⥤ C) (ι_D : D₀ ⥤ D) (u : C ⥤ D)
variable (e : i ⋙ ι_D ≅ ι_C ⋙ u)
variable (K₀ : GrothendieckTopology D₀) (J : GrothendieckTopology C) (K : GrothendieckTopology D)

include ι_C e in
/-- **Abstract Cartan acyclicity for pro-sites.** If every `K`-covering sieve on `ι_D.obj U₀`
refines through a morphism `q : W ⟶ U₀` in `D₀` (generating a `K`-covering sieve) together with
a finite family `j k : V k ⟶ ι_D.obj W` factoring through the sieve such that
`∐ ℤ[V k] ⟶ ℤ[ι_D.obj W]` is an isomorphism, then for every injective `J`-sheaf `F`,
`Ext^{n+1}(ℤ[ι_D.obj U₀], u^* F) = 0`.

Note that closure of `ι_D.essImage` under Čech nerves of `ι_D.map q` is deduced automatically
from `HasPullbacks D₀` and `PreservesLimitsOfShape WalkingCospan ι_D` via `CechTower`. -/
theorem subsingleton_ext_sheafPullback_injective
    [HasPullbacks C₀] [HasPullbacks D₀]
    [HasFiniteWidePullbacks C] [HasFiniteWidePullbacks D]
    [PreservesLimitsOfShape WalkingCospan i]
    [PreservesLimitsOfShape WalkingCospan ι_C]
    [PreservesLimitsOfShape WalkingCospan ι_D]
    [u.IsContinuous J K] [ι_D.IsContinuous K₀ K] [ι_D.IsDenseSubsite K₀ K]
    [u.Full] [u.Faithful] [ι_C.Full] [ι_C.Faithful]
    [Functor.IsPro.{w} i]
    [HasSheafify J AddCommGrpCat.{max w' v₂ v₃}]
    [HasSheafify K AddCommGrpCat.{max w' v₂ v₃}]
    [HasWeakSheafify K₀ AddCommGrpCat.{max w' v₂ v₃}]
    [K.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{max w' v₂ v₃})]
    [K.WEqualsLocallyBijective AddCommGrpCat.{max w' v₂ v₃}]
    [K.WEqualsLocallyBijective (Type (max w' v₂ v₃))]
    [HasExt.{wExt} (Sheaf K AddCommGrpCat.{max w' v₂ v₃})]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{max w' v₂ v₃})]
    [∀ G : Cᵒᵖ ⥤ AddCommGrpCat.{max w' v₂ v₃}, u.op.HasPointwiseLeftKanExtension G]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{max w' v₂ v₃} J K).IsRightAdjoint]
    [(ι_D.sheafPushforwardContinuous AddCommGrpCat.{max w' v₂ v₃} K₀ K).IsEquivalence]
    [PreservesFilteredColimitsOfSize.{w, w}
      (CategoryTheory.forget AddCommGrpCat.{max w' v₂ v₃})]
    (hlan : ∀ F : Sheaf J AddCommGrpCat.{max w' v₂ v₃},
      Presheaf.IsSheaf K₀ (ι_D.op ⋙ u.op.lan.obj F.obj))
    (hpres : ∀ F : Sheaf J AddCommGrpCat.{max w' v₂ v₃},
      Functor.PreservesRelativeFilteredColimits.{w} i (ι_D.op ⋙ u.op.lan.obj F.obj))
    (hrefine : ∀ (U₀ : D₀) (R : Sieve (ι_D.obj U₀)), R ∈ K (ι_D.obj U₀) →
      ∃ (W : D₀) (q : W ⟶ U₀) (ι : Type t) (_ : Finite ι)
        (V : ι → D) (j : ∀ k, V k ⟶ ι_D.obj W)
        (_ : HasCoproduct fun k ↦ (freeAbelianSheafFunctor.{max w' v₂} K).obj (V k))
        (_ : HasBiproduct fun k ↦ (freeAbelianSheafFunctor.{max w' v₂} K).obj (V k)),
        Sieve.generate (Presieve.singleton (ι_D.map q)) ∈ K (ι_D.obj U₀) ∧
        (∀ k, R.arrows (j k ≫ ι_D.map q)) ∧
        IsIso (Sigma.desc fun k ↦ (freeAbelianSheafFunctor.{max w' v₂} K).map (j k)))
    (F : Sheaf J AddCommGrpCat.{max w' v₂ v₃}) (hF : Injective F) (U : D₀) (n : ℕ) :
    Subsingleton (Ext ((freeAbelianSheafFunctor.{max w' v₂} K).obj (ι_D.obj U))
      ((u.sheafPullback _ J K).obj F) (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  refine Sheaf.ext_free_eq_zero_of_cech.{wExt, max w' v₂} (fun X : D ↦ ι_D.essImage X)
    ((u.sheafPullback _ J K).obj F) ?_ n ⟨U, ⟨Iso.refl _⟩⟩ ξ
  rintro X ⟨U₀, ⟨eX⟩⟩ R hR
  have hR' : R.pullback eX.hom ∈ K (ι_D.obj U₀) := K.pullback_stable eX.hom hR
  obtain ⟨W, q, ι, hfin, V, j, hcop, hbip, hqcov, hmem, hiso⟩ :=
    hrefine U₀ (R.pullback eX.hom) hR'
  refine ⟨ι_D.obj W, ι_D.map q ≫ eX.hom, ?_, ?_, ?_, ?_⟩
  · -- `Sieve.generate {ι_D.map q ≫ eX.hom}` is covering, being transported from `ι_D.map q`.
    have hpull : (Sieve.generate (Presieve.singleton (ι_D.map q ≫ eX.hom))).pullback eX.hom ≥
        Sieve.generate (Presieve.singleton (ι_D.map q)) := by
      rintro Z g ⟨Y, a, b, ⟨⟩, rfl⟩
      exact ⟨_, a, ι_D.map q ≫ eX.hom, Presieve.singleton.mk, by simp [Category.assoc]⟩
    have hcov' : (Sieve.generate (Presieve.singleton (ι_D.map q ≫ eX.hom))).pullback eX.hom ∈
        K (ι_D.obj U₀) :=
      K.superset_covering hpull hqcov
    simpa [Sieve.pullback_comp] using K.pullback_stable eX.inv hcov'
  · -- Every level of the Čech nerve lies in `ι_D.essImage`, via `CechTower`.
    intro k
    obtain ⟨A, _, _, presW, presU, fW, hq⟩ := Functor.IsPro.hom_exists (F := i) q
    let T := cechTower (i := i) (ι_C := ι_C) (ι_D := ι_D) hq.symm k
    exact ⟨T.M, ⟨T.pro.iso ≪≫ (cechNerveCompIso (ι_D.map q) eX).app (op ⦋k⦌)⟩⟩
  · -- Every positive-degree Čech cocycle is a coboundary, transported along `eX`.
    intro m φ hφ
    exact exists_cechFreeD_comp_of_iso.{max w' v₂} (ι_D.map q) eX
      (fun φ' hφ' ↦ exists_coboundary i ι_C ι_D u e K₀ J K hlan hpres q F hF m φ' hφ') φ hφ
  · -- Vanishing on `R` implies vanishing along `ι_D.map q ≫ eX.hom`.
    intro p ξ' hξ'
    have hI : IsIso (Sigma.desc fun k ↦ (freeAbelianSheafFunctor.{max w' v₂} K).map (j k)) := hiso
    refine Abelian.Ext.comp_eq_zero_of_isIso_sigmaDesc
      ((freeAbelianSheafFunctor.{max w' v₂} K).map (ι_D.map q ≫ eX.hom))
      (fun k ↦ (freeAbelianSheafFunctor.{max w' v₂} K).map (j k)) (p + 1) ξ' fun k ↦ ?_
    rw [← Functor.map_comp, ← Category.assoc]
    exact hξ' ((j k ≫ ι_D.map q) ≫ eX.hom) (hmem k)

end ProSite

namespace Site

/-! ### Abstract `Ext` and sheaf cohomology comparison along a fully faithful exact pullback -/

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]
variable (ι_C : C₀ ⥤ C) (u : C ⥤ D)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

section Generators

variable [HasSheafify J AddCommGrpCat.{max w v₂}]
variable [∀ ι : Type (max u₀ w v₂),
  HasColimitsOfShape (Discrete ι) (Sheaf J AddCommGrpCat.{max w v₂})]

/-- The index type for the family of free abelian `J`-sheaves on `ι_C.obj V` (`V : C₀`)
mapping to a `J`-sheaf `X`. -/
def GeneratorIndex (X : Sheaf J AddCommGrpCat.{max w v₂}) : Type (max u₀ w v₂) :=
  (V : C₀) ×
    ((sheafToPresheaf J AddCommGrpCat.{max w v₂}).obj X ⋙
      CategoryTheory.forget AddCommGrpCat.{max w v₂}).obj (op (ι_C.obj V))

/-- The generating family of free abelian sheaves indexed by `GeneratorIndex`. -/
noncomputable abbrev generatorFamily (X : Sheaf J AddCommGrpCat.{max w v₂})
    (idx : GeneratorIndex ι_C J X) : Sheaf J AddCommGrpCat.{max w v₂} :=
  (freeAbelianSheafFunctor.{w} J).obj (ι_C.obj idx.1)

/-- The canonical morphism from the coproduct of free abelian sheaves on `C₀`-objects to `X`. -/
noncomputable def generatorTo (X : Sheaf J AddCommGrpCat.{max w v₂}) :
    ∐ generatorFamily.{w} ι_C J X ⟶ X :=
  Sigma.desc fun idx ↦ freeAbelianSheafHomEquiv.symm idx.2

lemma isLocallySurjective_generatorTo [ι_C.IsCoverDense J]
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{max w v₂})]
    (X : Sheaf J AddCommGrpCat.{max w v₂}) :
    Presheaf.IsLocallySurjective J (generatorTo.{w} ι_C J X).hom := by
  constructor
  intro U s
  refine J.superset_covering ?_ (ι_C.is_cover_of_isCoverDense J U)
  rintro W g ⟨hg⟩
  let idx : GeneratorIndex.{w} ι_C J X := ⟨hg.obj,
    ((sheafToPresheaf J AddCommGrpCat.{max w v₂}).obj X ⋙
      CategoryTheory.forget AddCommGrpCat.{max w v₂}).map hg.map.op s⟩
  refine ⟨freeAbelianSheafHomEquiv
    ((freeAbelianSheafFunctor.{w} J).map hg.lift ≫
      Sigma.ι (generatorFamily.{w} ι_C J X) idx), ?_⟩
  have h1 : ((freeAbelianSheafFunctor.{w} J).map hg.lift ≫
      Sigma.ι (generatorFamily.{w} ι_C J X) idx) ≫ generatorTo.{w} ι_C J X =
      (freeAbelianSheafFunctor.{w} J).map hg.lift ≫ freeAbelianSheafHomEquiv.symm idx.2 := by
    rw [Category.assoc, generatorTo, Sigma.ι_comp_desc]
  have h2 := freeAbelianSheafHomEquiv_naturality_right
    ((freeAbelianSheafFunctor.{w} J).map hg.lift ≫
      Sigma.ι (generatorFamily.{w} ι_C J X) idx) (generatorTo.{w} ι_C J X)
  rw [h1] at h2
  have h3 := freeAbelianSheafHomEquiv_naturality_left.{w} hg.lift
    (freeAbelianSheafHomEquiv.{w}.symm idx.2)
  rw [Equiv.apply_symm_apply] at h3
  rw [h3] at h2
  refine h2.symm.trans ?_
  change ((sheafToPresheaf J AddCommGrpCat.{max w v₂}).obj X ⋙
      CategoryTheory.forget AddCommGrpCat.{max w v₂}).map hg.lift.op
      (((sheafToPresheaf J AddCommGrpCat.{max w v₂}).obj X ⋙
        CategoryTheory.forget AddCommGrpCat.{max w v₂}).map hg.map.op s) = _
  rw [← Functor.map_comp_apply, ← op_comp, hg.fac]
  rfl

lemma epi_generatorTo [ι_C.IsCoverDense J]
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{max w v₂})]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max w v₂}]
    (X : Sheaf J AddCommGrpCat.{max w v₂}) :
    Epi (generatorTo.{w} ι_C J X) :=
  haveI : Sheaf.IsLocallySurjective (generatorTo.{w} ι_C J X) :=
    isLocallySurjective_generatorTo.{w} ι_C J X
  Sheaf.epi_of_isLocallySurjective _

end Generators

/-- **Abstract comparison of `Ext`-groups along a sheaf pullback.** Let `u : C ⥤ D` be a
continuous functor whose sheaf pullback `u^* : Sh(C, J, Ab) ⥤ Sh(D, K, Ab)` is exact, fully
faithful, and preserves small coproducts. If `ι_C : C₀ ⥤ C` is cover-dense and `u^*` sends
every free abelian sheaf `ℤ[ι_C V]` (`V : C₀`) to an object acyclic for `u^* I` for every
injective `I`, then `u^*` induces bijections on all `Ext`-groups. -/
theorem mapExt_bijective_sheafPullback
    [u.IsContinuous J K] [ι_C.IsCoverDense J]
    [HasSheafify J AddCommGrpCat.{max w v₂ v₃}]
    [HasSheafify K AddCommGrpCat.{max w v₂ v₃}]
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{max w v₂ v₃})]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max w v₂ v₃}]
    [∀ ι : Type (max u₀ w v₂ v₃),
      HasColimitsOfShape (Discrete ι) (Sheaf J AddCommGrpCat.{max w v₂ v₃})]
    [∀ ι : Type (max u₀ w v₂ v₃),
      HasColimitsOfShape (Discrete ι) (Sheaf K AddCommGrpCat.{max w v₂ v₃})]
    [HasExt.{wExt} (Sheaf J AddCommGrpCat.{max w v₂ v₃})]
    [HasExt.{wExt} (Sheaf K AddCommGrpCat.{max w v₂ v₃})]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max w v₂ v₃})]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{max w v₂ v₃})]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{max w v₂ v₃} J K).IsRightAdjoint]
    [(u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).Full]
    [(u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).Faithful]
    [(u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).Additive]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K)]
    [PreservesFiniteColimits (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K)]
    [PreservesColimitsOfSize.{max u₀ w v₂ v₃, max u₀ w v₂ v₃}
      (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K)]
    (hacyc : ∀ (V : C₀) (I : Sheaf J AddCommGrpCat.{max w v₂ v₃}), Injective I → ∀ n : ℕ,
      Subsingleton (Ext
        ((u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).obj
          ((freeAbelianSheafFunctor.{max w v₃} J).obj (ι_C.obj V)))
        ((u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).obj I) (n + 1)))
    (F G : Sheaf J AddCommGrpCat.{max w v₂ v₃}) (n : ℕ) :
    Function.Bijective
      ((u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).mapExtAddHom F G n) := by
  refine Functor.mapExt_bijective_of_exists_epi
    (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K) (fun X ↦ ?_) F G n
  refine ⟨∐ generatorFamily.{max w v₃} ι_C J X, generatorTo.{max w v₃} ι_C J X,
    epi_generatorTo.{max w v₃} ι_C J X, fun I hI k ↦ ?_⟩
  refine Abelian.Ext.subsingleton_of_iso
    (PreservesCoproduct.iso (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K)
      (generatorFamily.{max w v₃} ι_C J X)).symm _ ?_
  refine subsingleton_ext_coproduct
    (fun idx ↦ (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).obj
      (generatorFamily.{max w v₃} ι_C J X idx)) k
    ((u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).obj I)
    (fun idx q hq _ ↦ ?_) (k + 1) k.succ_pos le_rfl
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq).symm⟩
  exact hacyc idx.1 I hI m

/-- **Abstract sheaf cohomology comparison** ([BS15, Corollary 5.1.6]): whenever `u^*` induces
bijections on all `Ext`-groups and preserves the constant sheaf `ℤ`, the sheaf cohomology of
`u^* K` agrees with the sheaf cohomology of `K`. -/
noncomputable def sheafHAddEquiv
    [u.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{max w v₂ v₃}]
    [HasSheafify K AddCommGrpCat.{max w v₂ v₃}]
    [HasExt.{wExt} (Sheaf J AddCommGrpCat.{max w v₂ v₃})]
    [HasExt.{wExt} (Sheaf K AddCommGrpCat.{max w v₂ v₃})]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{max w v₂ v₃} J K).IsRightAdjoint]
    [(u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).Additive]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K)]
    [PreservesFiniteColimits (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K)]
    (eConst : (u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).obj
        ((constantSheaf J AddCommGrpCat.{max w v₂ v₃}).obj
          (AddCommGrpCat.of (ULift.{max w v₂ v₃} ℤ))) ≅
      (constantSheaf K AddCommGrpCat.{max w v₂ v₃}).obj
        (AddCommGrpCat.of (ULift.{max w v₂ v₃} ℤ)))
    (hbij : ∀ (F G : Sheaf J AddCommGrpCat.{max w v₂ v₃}) (n : ℕ),
      Function.Bijective
        ((u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).mapExtAddHom F G n))
    (G : Sheaf J AddCommGrpCat.{max w v₂ v₃}) (n : ℕ) :
    Sheaf.H ((u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).obj G) n ≃+ Sheaf.H G n :=
  (Abelian.Ext.precompAddEquiv eConst
      ((u.sheafPullback AddCommGrpCat.{max w v₂ v₃} J K).obj G) n).trans
    (AddEquiv.ofBijective _ (hbij
      ((constantSheaf J AddCommGrpCat.{max w v₂ v₃}).obj
        (AddCommGrpCat.of (ULift.{max w v₂ v₃} ℤ))) G n)).symm

end Site

end CategoryTheory
