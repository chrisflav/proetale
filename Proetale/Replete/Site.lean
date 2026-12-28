/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.CategoryTheory.Sites.Abelian
import Proetale.Mathlib.CategoryTheory.Sites.SheafCohomology.LocallyVanish
import Proetale.Replete.WeaklyContractible

/-!
# Weakly contractible objects and enough projectives in abelian sheaf categories

For any site `(D, K)` with abelian sheafification, we characterize when a free abelian sheaf
`ℤ[W]` is projective in `Sheaf K Ab`, relate this to surjectivity of epimorphisms on sections
over `W`, and deduce `EnoughProjectives (Sheaf K Ab)` — hence `IsReplete` and AB4* — whenever
a cover-dense subsite has enough weakly contractible covers.
-/

universe w t v₀ v u₀ u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}

section SectionsPi

variable [HasSheafify K AddCommGrpCat.{max w v}]

/-- If a family `j k : V k ⟶ W` induces an isomorphism `∐ ℤ[V k] ≅ ℤ[W]` of free abelian
sheaves, then restriction to the pieces `V k` is bijective on sections of any abelian sheaf. -/
theorem bijective_sections_pi_of_isIso_sigmaDesc {ι : Type t} {W : D} {V : ι → D}
    (j : ∀ k, V k ⟶ W)
    [HasCoproduct fun k ↦ (freeAbelianSheafFunctor.{w} K).obj (V k)]
    [IsIso (Sigma.desc fun k ↦ (freeAbelianSheafFunctor.{w} K).map (j k))]
    (F : Sheaf K AddCommGrpCat.{max w v}) :
    Function.Bijective (fun (s : F.obj.obj (op W)) (k : ι) ↦ F.obj.map (j k).op s) := by
  let Fk : ι → Sheaf K AddCommGrpCat.{max w v} :=
    fun k ↦ (freeAbelianSheafFunctor.{w} K).obj (V k)
  let d : (∐ Fk) ⟶ (freeAbelianSheafFunctor.{w} K).obj W :=
    Sigma.desc fun k ↦ (freeAbelianSheafFunctor.{w} K).map (j k)
  have h1 : Function.Bijective (fun (s : (freeAbelianSheafFunctor.{w} K).obj W ⟶ F) ↦ d ≫ s) :=
    ⟨fun _ _ h ↦ (cancel_epi d).mp h, fun r ↦ ⟨inv d ≫ r, by simp⟩⟩
  have h2 : Function.Bijective (fun (r : (∐ Fk) ⟶ F) k ↦
      freeAbelianSheafHomEquiv.{w} (U := V k) (F := F) (Sigma.ι Fk k ≫ r)) := by
    refine ⟨fun r₁ r₂ hrr ↦ Sigma.hom_ext _ _ fun k ↦
        freeAbelianSheafHomEquiv.{w}.injective (congrFun hrr k),
      fun p ↦ ⟨Sigma.desc fun k ↦ (freeAbelianSheafHomEquiv.{w} (U := V k) (F := F)).symm (p k),
        ?_⟩⟩
    funext k
    dsimp only
    rw [Sigma.ι_comp_desc, Equiv.apply_symm_apply]
  have key : (fun (s : F.obj.obj (op W)) (k : ι) ↦ F.obj.map (j k).op s) =
      (fun (r : (∐ Fk) ⟶ F) k ↦
          freeAbelianSheafHomEquiv.{w} (U := V k) (F := F) (Sigma.ι Fk k ≫ r)) ∘
        (fun s ↦ d ≫ s) ∘
        (fun s ↦ (freeAbelianSheafHomEquiv.{w} (U := W) (F := F)).symm s) := by
    funext s k
    dsimp only [Function.comp_apply]
    have hι : Sigma.ι Fk k ≫ d = (freeAbelianSheafFunctor.{w} K).map (j k) :=
      Sigma.ι_comp_desc _ k
    rw [← Category.assoc, hι, freeAbelianSheafHomEquiv_naturality_left, Equiv.apply_symm_apply]
    rfl
  rw [key]
  exact (h2.comp h1).comp (freeAbelianSheafHomEquiv.{w} (U := W) (F := F)).symm.bijective

/-- An abelian sheaf `ℤ[W]` is projective if and only if every epimorphism of abelian sheaves
is surjective on sections over `W`. -/
lemma projective_freeAbelianSheaf_iff (W : D) :
    Projective ((freeAbelianSheafFunctor.{w} K).obj W) ↔
      ∀ {F G : Sheaf K AddCommGrpCat.{max w v}} (φ : F ⟶ G) [Epi φ],
        Function.Surjective (ConcreteCategory.hom (φ.hom.app (op W))) := by
  constructor
  · intro hP F G φ _ t
    let f : (freeAbelianSheafFunctor.{w} K).obj W ⟶ G := freeAbelianSheafHomEquiv.{w}.symm t
    refine ⟨freeAbelianSheafHomEquiv.{w} (Projective.factorThru f φ), ?_⟩
    have h1 := freeAbelianSheafHomEquiv_naturality_right (Projective.factorThru f φ) φ
    rw [Projective.factorThru_comp, Equiv.apply_symm_apply] at h1
    exact h1.symm
  · intro h
    refine ⟨fun {F G} f φ _ ↦ ?_⟩
    obtain ⟨u, hu⟩ := h φ (freeAbelianSheafHomEquiv.{w} f)
    refine ⟨freeAbelianSheafHomEquiv.{w}.symm u, ?_⟩
    apply freeAbelianSheafHomEquiv.{w}.injective
    rw [freeAbelianSheafHomEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hu

/-- If every `K`-covering sieve on `W` admits a split morphism `q : W' ⟶ W` together with a
finite family `j k : V k ⟶ W'` factoring through the sieve whose free abelian sheaves sum
isomorphically to `ℤ[W']`, then every epimorphism of abelian sheaves is surjective on
sections over `W` (equivalently, `ℤ[W]` is projective). -/
lemma surjective_app_of_epi_of_split
    [K.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{max w v})]
    [K.WEqualsLocallyBijective AddCommGrpCat.{max w v}]
    {W : D}
    (hsplit : ∀ R : Sieve W, R ∈ K W →
      ∃ (W' : D) (q : W' ⟶ W) (s : W ⟶ W') (_ : s ≫ q = 𝟙 W)
        (ι : Type t) (V : ι → D) (j : ∀ k, V k ⟶ W')
        (_ : HasCoproduct fun k ↦ (freeAbelianSheafFunctor.{w} K).obj (V k))
        (_ : IsIso (Sigma.desc fun k ↦ (freeAbelianSheafFunctor.{w} K).map (j k))),
        ∀ k, R.arrows (j k ≫ q))
    {F G : Sheaf K AddCommGrpCat.{max w v}} (φ : F ⟶ G) [Epi φ] :
    Function.Surjective (ConcreteCategory.hom (φ.hom.app (op W))) := by
  intro t
  have hls : Presheaf.IsLocallySurjective K φ.hom :=
    (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{max w v}) φ).2 inferInstance
  obtain ⟨W', q, s, hs, ι, V, j, hcop, hiso, hmem⟩ := hsplit _ (hls.imageSieve_mem t)
  obtain ⟨u, hu⟩ := (bijective_sections_pi_of_isIso_sigmaDesc.{w} j F).2
    (fun k ↦ Presheaf.localPreimage φ.hom t (j k ≫ q) (hmem k))
  have hu' : ∀ k, F.obj.map (j k).op u = Presheaf.localPreimage φ.hom t (j k ≫ q) (hmem k) :=
    fun k ↦ congrFun hu k
  have hφu : ConcreteCategory.hom (φ.hom.app (op W')) u = G.obj.map q.op t := by
    refine (bijective_sections_pi_of_isIso_sigmaDesc.{w} j G).1 ?_
    funext k
    calc G.obj.map (j k).op (ConcreteCategory.hom (φ.hom.app (op W')) u)
        = ConcreteCategory.hom (φ.hom.app (op (V k))) (F.obj.map (j k).op u) :=
          (NatTrans.naturality_apply φ.hom (j k).op u).symm
      _ = ConcreteCategory.hom (φ.hom.app (op (V k)))
            (Presheaf.localPreimage φ.hom t (j k ≫ q) (hmem k)) := by rw [hu' k]
      _ = G.obj.map (j k ≫ q).op t := Presheaf.app_localPreimage φ.hom t _ (hmem k)
      _ = G.obj.map (j k).op (G.obj.map q.op t) := by
          rw [op_comp, Functor.map_comp]; rfl
  refine ⟨F.obj.map s.op u, ?_⟩
  rw [NatTrans.naturality_apply φ.hom s.op u, hφu]
  change (G.obj.map q.op ≫ G.obj.map s.op) t = t
  rw [← Functor.map_comp, ← op_comp, hs, op_id, Functor.map_id]
  exact ConcreteCategory.id_apply t

end SectionsPi

section EnoughProjectives

variable [HasSheafify K AddCommGrpCat.{max w v}]
variable [K.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{max w v})]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{max w v}]

/-- If `ι_D : D₀ ⥤ D` is cover-dense and every object of `D₀` admits a covering morphism
from a member of a family `P : D → Prop`, then any morphism of abelian sheaves that is
surjective on sections over all `P`-objects is an epimorphism. -/
lemma epi_of_forall_surjective_app {D₀ : Type u₀} [Category.{v₀} D₀] (ι_D : D₀ ⥤ D)
    [ι_D.IsCoverDense K] (P : D → Prop)
    (hcov : ∀ U : D₀, ∃ (W : D) (q : W ⟶ ι_D.obj U),
      Sieve.generate (Presieve.singleton q) ∈ K (ι_D.obj U) ∧ P W)
    {F G : Sheaf K AddCommGrpCat.{max w v}} (φ : F ⟶ G)
    (h : ∀ W : D, P W → Function.Surjective (ConcreteCategory.hom (φ.hom.app (op W)))) :
    Epi φ := by
  refine (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{max w v}) φ).1 ?_
  refine ⟨fun {X} t ↦ ?_⟩
  refine K.transitive (Functor.is_cover_of_isCoverDense ι_D K X) _ ?_
  intro Y f hf
  obtain ⟨⟨U, lift, gmap, fac⟩⟩ := hf
  obtain ⟨W, q, hqcov, hPW⟩ := hcov U
  refine K.superset_covering ?_ (K.pullback_stable lift hqcov)
  rintro Z gz ⟨Z', l, m, hm, hcomp⟩
  cases hm
  obtain ⟨v, hv⟩ := h W hPW (G.obj.map (q ≫ gmap).op t)
  refine ⟨F.obj.map l.op v, ?_⟩
  calc ConcreteCategory.hom (φ.hom.app (op Z)) (F.obj.map l.op v)
      = G.obj.map l.op (ConcreteCategory.hom (φ.hom.app (op W)) v) :=
        NatTrans.naturality_apply φ.hom l.op v
    _ = G.obj.map l.op (G.obj.map (q ≫ gmap).op t) := by rw [hv]
    _ = G.obj.map (l ≫ q ≫ gmap).op t := by
        change (G.obj.map (q ≫ gmap).op ≫ G.obj.map l.op) t = _
        rw [← Functor.map_comp, ← op_comp]
    _ = G.obj.map (gz ≫ f).op t := by rw [← Category.assoc, hcomp, Category.assoc, fac]

/-- If `ι_D : D₀ ⥤ D` is cover-dense and every object of `D₀` admits a covering morphism
from a `P`-object whose free abelian sheaf `ℤ[W]` is projective, then `Sheaf K Ab` has
enough projectives (hence is replete and satisfies AB4*). -/
lemma enoughProjectives_of_coverDense {D₀ : Type u₀} [Category.{v₀} D₀] (ι_D : D₀ ⥤ D)
    [ι_D.IsCoverDense K] (P : D → Prop)
    (hproj : ∀ W : D, P W → Projective ((freeAbelianSheafFunctor.{w} K).obj W))
    (hcov : ∀ U : D₀, ∃ (W : D) (q : W ⟶ ι_D.obj U),
      Sieve.generate (Presieve.singleton q) ∈ K (ι_D.obj U) ∧ P W)
    [∀ ι : Type (max u w v),
      HasColimitsOfShape (Discrete ι) (Sheaf K AddCommGrpCat.{max w v})] :
    EnoughProjectives (Sheaf K AddCommGrpCat.{max w v}) := by
  refine ⟨fun X ↦ ⟨?_⟩⟩
  let Idx : Type (max u w v) :=
    Σ W : { W : D // P W },
      ((sheafToPresheaf K AddCommGrpCat.{max w v}).obj X ⋙
        CategoryTheory.forget AddCommGrpCat.{max w v}).obj (op W.val)
  let fam : Idx → Sheaf K AddCommGrpCat.{max w v} :=
    fun idx ↦ (freeAbelianSheafFunctor.{w} K).obj idx.1.val
  let π : (∐ fam) ⟶ X := Sigma.desc fun idx ↦ freeAbelianSheafHomEquiv.{w}.symm idx.2
  have hP : Projective (∐ fam) := by
    refine ⟨fun {E Y} f e _ ↦ ?_⟩
    have (idx : Idx) : Projective (fam idx) := hproj idx.1.val idx.1.property
    refine ⟨Sigma.desc fun idx ↦ Projective.factorThru (Sigma.ι fam idx ≫ f) e, ?_⟩
    refine Sigma.hom_ext _ _ fun idx ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, Projective.factorThru_comp]
  have hE : Epi π := by
    refine epi_of_forall_surjective_app.{w} ι_D P hcov π fun W hPW t ↦ ?_
    let idx : Idx := ⟨⟨W, hPW⟩, t⟩
    refine ⟨freeAbelianSheafHomEquiv.{w} (Sigma.ι fam idx), ?_⟩
    have h1 := freeAbelianSheafHomEquiv_naturality_right (Sigma.ι fam idx) π
    rw [show Sigma.ι fam idx ≫ π = freeAbelianSheafHomEquiv.{w}.symm t from
      Sigma.ι_comp_desc _ idx, Equiv.apply_symm_apply] at h1
    exact h1.symm
  exact ⟨∐ fam, π⟩

end EnoughProjectives

end CategoryTheory.Sheaf
