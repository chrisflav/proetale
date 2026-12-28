/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Topology.Category.TopCat.Basic

/-!
# General sheaves of continuous maps on a site over `TopCat`

Given any site `(C, J)` equipped with a functor `F : C ⥤ TopCat`, we prove two general
theorems for sheaves of continuous maps `U ↦ C(F.obj U, M)` into topological abelian
groups `M` (independent of `Etale` or `WeaklyEtale`, hence applicable to all Regime 1 and
Regime 2 sites over `Scheme`):

- `CategoryTheory.Site.isIso_constantToContinuousMapSheaf` (abstract Bhatt–Scholze, Lemma 4.2.12):
  if `⊥ ∈ J U` whenever `F.obj U` is empty and every continuous map `F.obj U → M` is locally
  constant on a `J`-covering sieve, then the canonical map from the constant sheaf `A` to
  a sheaf whose sections are `C(F.obj U, M)` is an isomorphism.
- `CategoryTheory.Site.isLimitSheaf_of_sections_existsUnique`: a cone `c` in `Sheaf J Ab` is a
  limit cone whenever, for every `U : C`, every compatible family of sections over `U` arises
  from a unique section of the cone point over `U`.
-/

universe w' w t' v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Site

section ConstantSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (F : C ⥤ TopCat.{t'})
variable {M : Type*} [TopologicalSpace M]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **Abstract Bhatt–Scholze, Lemma 4.2.12.** Let `G : Sheaf J Ab` be a sheaf whose sections
at `V` are identified with `C(F.obj V, M)` (compatibly with restriction by precomposition
along `F.map`), let `A : Ab` have underlying set identified with `M` via `eA`, and let
`g : A ⟶ G(t)` send `a` to the constant function `eA a` on a terminal object `t`. If the
empty sieve covers every object with empty underlying space and every continuous map
`F.obj V → M` is locally constant on a `J`-covering sieve, then the canonical map from the
constant sheaf `A` to `G` is an isomorphism. -/
lemma isIso_constantToContinuousMapSheaf
    {t : C} (ht : IsTerminal t)
    (A : AddCommGrpCat.{w}) (eA : ToType A ≃ M)
    (G : Sheaf J AddCommGrpCat.{w})
    (e : ∀ V : C, ToType (G.obj.obj (op V)) ≃ C(F.obj V, M))
    (he_map : ∀ {V W : C} (f : W ⟶ V) (s : G.obj.obj (op V)),
      e W (G.obj.map f.op s) = (e V s).comp (F.map f).hom)
    (g : A ⟶ G.obj.obj (op t))
    (hg : ∀ a : A, e t (g a) = ⟨fun _ ↦ eA a, continuous_const⟩)
    (hbot : ∀ V : C, IsEmpty (F.obj V) → (⊥ : Sieve V) ∈ J V)
    (hloc : ∀ (V : C) (φ : C(F.obj V, M)),
      ∃ R : Sieve V, R ∈ J V ∧
        ∀ ⦃W : C⦄ (f : W ⟶ V), R.arrows f →
          ∃ m : M, ∀ x : F.obj W, φ ((F.map f) x) = m) :
    IsIso (((constantSheafAdj J AddCommGrpCat.{w} ht).homEquiv A G).symm g) := by
  let ψ : (Functor.const Cᵒᵖ).obj A ⟶ G.obj :=
    ((constantPresheafAdj AddCommGrpCat.{w} ht).homEquiv A G.obj).symm g
  have hψapp : ∀ (V : C) (a : A),
      e V (ψ.app (op V) a) = ⟨fun _ ↦ eA a, continuous_const⟩ := by
    intro V a
    have h1 : ψ.app (op V) a = G.obj.map (ht.from V).op (g a) := rfl
    rw [h1, he_map (ht.from V) (g a), hg a]
    rfl
  have hinj : Presheaf.IsLocallyInjective J ψ := by
    constructor
    intro V a₁ a₂ h
    by_cases hV : Nonempty (F.obj V.unop)
    · obtain ⟨v⟩ := hV
      have h1 : e V.unop (ψ.app V a₁) = e V.unop (ψ.app V a₂) := congrArg (e V.unop) h
      rw [hψapp V.unop a₁, hψapp V.unop a₂] at h1
      have h2 : a₁ = a₂ := eA.injective (ContinuousMap.congr_fun h1 v)
      rw [h2, Presheaf.equalizerSieve_self_eq_top]
      exact J.top_mem _
    · have : IsEmpty (F.obj V.unop) := not_nonempty_iff.mp hV
      exact J.superset_covering bot_le (hbot V.unop this)
  have hsurj : Presheaf.IsLocallySurjective J ψ := by
    constructor
    intro V s
    obtain ⟨R, hR, hconst⟩ := hloc V (e V s)
    refine J.superset_covering ?_ hR
    rintro W f hf
    obtain ⟨m, hm⟩ := hconst f hf
    refine ⟨eA.symm m, (e W).injective ?_⟩
    rw [hψapp W (eA.symm m), he_map f s]
    exact ContinuousMap.ext fun x ↦ by simp [hm x]
  have hW : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map ψ) := by
    rw [← GrothendieckTopology.W_iff]
    exact J.W_of_isLocallyBijective ψ
  have heq : ((constantSheafAdj J AddCommGrpCat.{w} ht).homEquiv A G).symm g =
      (presheafToSheaf J AddCommGrpCat.{w}).map ψ ≫
        (sheafificationAdjunction J AddCommGrpCat.{w}).counit.app G := by
    change ((constantSheafAdj J AddCommGrpCat.{w} ht).homEquiv A G).symm g =
      ((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ G).symm ψ
    unfold constantSheafAdj
    rw [Adjunction.comp_homEquiv]
    rfl
  rw [heq]
  infer_instance

end ConstantSheaf

section LimitCone

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- **General limit criterion for sheaves.** A cone `c` in `Sheaf J Ab` over a diagram
`D : I ⥤ Sheaf J Ab` is a limit cone as soon as, for every object `U : C`, every compatible
family of sections `s : ∀ i, (D.obj i)(U)` arises from a unique section `x : c.pt(U)`
restricting to `s i` along `c.π.app i`. -/
noncomputable def isLimitSheaf_of_sections_existsUnique
    {I : Type w'} [SmallCategory I] [UnivLE.{w', w}]
    {D : I ⥤ Sheaf J AddCommGrpCat.{w}} (c : Cone D)
    (h : ∀ (U : C) (s : ∀ i : I, (D.obj i).obj.obj (op U)),
      (∀ {i j : I} (f : i ⟶ j), (D.map f).hom.app (op U) (s i) = s j) →
      ∃! x : c.pt.obj.obj (op U), ∀ i : I, (c.π.app i).hom.app (op U) x = s i) :
    IsLimit c := by
  have : ReflectsLimitsOfShape I (CategoryTheory.forget AddCommGrpCat.{w}) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  apply isLimitOfReflects (sheafToPresheaf J AddCommGrpCat.{w})
  refine evaluationJointlyReflectsLimits _ fun U ↦ ?_
  apply isLimitOfReflects (CategoryTheory.forget AddCommGrpCat.{w})
  refine ((Types.isLimit_iff _).mpr ?_).some
  intro s hs
  exact h U.unop s fun f ↦ hs f

end LimitCone

end CategoryTheory.Site
