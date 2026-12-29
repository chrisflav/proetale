import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Proetale.Mathlib.CategoryTheory.Sites.Sieves

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry.Scheme

section AffineOver

variable (P : MorphismProperty Scheme.{u}) (S : Scheme.{u})

/-- The forgetful functor from the small affine `P`-site `P.CostructuredArrow ⊤ Scheme.Spec S`
to `Scheme`. -/
noncomputable abbrev affineOverToScheme :
    P.CostructuredArrow ⊤ Scheme.Spec S ⥤ Scheme.{u} :=
  MorphismProperty.CostructuredArrow.toOver P Scheme.Spec S ⋙
    MorphismProperty.Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S

/-- The `P`-topology on the small affine `P`-site, induced along `Spec` from the small `P`-site. -/
noncomputable def affineOverTopology :
    GrothendieckTopology (P.CostructuredArrow ⊤ Scheme.Spec S) :=
  (MorphismProperty.CostructuredArrow.toOver P Scheme.Spec S).inducedTopology
    (S.smallGrothendieckTopology P)

/-- The Zariski topology on the small affine `P`-site. -/
noncomputable def affineOverZariskiTopology :
    GrothendieckTopology (P.CostructuredArrow ⊤ Scheme.Spec S) :=
  (Precoverage.comap (affineOverToScheme P S) zariskiPrecoverage).toGrothendieck

set_option backward.isDefEq.respectTransparency false in
lemma mem_affineOverTopology_iff [P.IsMultiplicative] [IsZariskiLocalAtSource P]
    [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
    {X : P.CostructuredArrow ⊤ Scheme.Spec S} (R : Sieve X) :
    R ∈ affineOverTopology P S X ↔
      Sieve.functorPushforward (affineOverToScheme P S) R ∈
        grothendieckTopology P ((affineOverToScheme P S).obj X) := by
  rw [affineOverTopology, Functor.mem_inducedTopology_iff_of_isCoverDense,
    smallGrothendieckTopology]
  refine (@Functor.mem_restrictedTopology_iff (P.Over ⊤ S) _ _ _
    (MorphismProperty.Over.forget P ⊤ S) (S.overGrothendieckTopology P)
    _ _ _ ((MorphismProperty.CostructuredArrow.toOver P Scheme.Spec S).obj X)
    (Sieve.functorPushforward
      (MorphismProperty.CostructuredArrow.toOver P Scheme.Spec S) R)).trans ?_
  rw [GrothendieckTopology.mem_over_iff, Sieve.functorPushforward_comp,
    Sieve.functorPushforward_comp]
  rfl

/-- The Zariski topology on the small affine `P`-site is coarser than the `P`-topology whenever
open immersions satisfy `P`. -/
lemma affineOverZariskiTopology_le_affineOverTopology [P.IsMultiplicative]
    [IsZariskiLocalAtSource P] [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P] :
    affineOverZariskiTopology P S ≤ affineOverTopology P S := by
  rw [affineOverZariskiTopology, Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro X R hR
  rw [Precoverage.mem_comap_iff] at hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff, mem_affineOverTopology_iff,
    ← Sieve.generate_map_eq_functorPushforward]
  have hle : @IsOpenImmersion ≤ P := fun _ _ _ _ ↦ IsZariskiLocalAtSource.of_isOpenImmersion _
  exact Precoverage.generate_mem_toGrothendieck (precoverage_mono hle _ hR)

/-- A single surjective morphism in the small affine `P`-site generates a covering sieve. -/
lemma generate_singleton_mem_affineOverTopology [P.IsMultiplicative]
    [IsZariskiLocalAtSource P] [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
    {X Y : P.CostructuredArrow ⊤ Scheme.Spec S} (f : X ⟶ Y)
    (hf : Function.Surjective ((affineOverToScheme P S).map f).base) :
    Sieve.generate (Presieve.singleton f) ∈ affineOverTopology P S Y := by
  have hPf : P ((affineOverToScheme P S).map f) := by
    refine MorphismProperty.of_postcomp (W := P) (W' := P) ((affineOverToScheme P S).map f)
      Y.hom Y.prop ?_
    have w : Spec.map f.left.unop ≫ Y.hom = X.hom :=
      MorphismProperty.Over.w ((MorphismProperty.CostructuredArrow.toOver P Scheme.Spec S).map f)
    change P (Spec.map f.left.unop ≫ Y.hom)
    rw [w]
    exact X.prop
  have : Sieve.generate ((Presieve.singleton f).map (affineOverToScheme P S)) ∈
      grothendieckTopology P ((affineOverToScheme P S).obj Y) := by
    refine Precoverage.generate_mem_toGrothendieck ?_
    rw [Presieve.map_singleton, singleton_mem_precoverage_iff]
    exact ⟨hf, hPf⟩
  rw [mem_affineOverTopology_iff, ← Sieve.generate_map_eq_functorPushforward]
  exact this

end AffineOver

namespace AffineEtale

variable (S : Scheme.{u})

noncomputable
abbrev toScheme : S.AffineEtale ⥤ Scheme :=
  AffineEtale.Spec _ ⋙ Etale.forget _ ⋙ Over.forget _

variable {S} in
lemma mem_topology_iff {X : S.AffineEtale} (R : Sieve X) :
    R ∈ topology S X ↔
      Sieve.functorPushforward (toScheme S) R ∈ etaleTopology ((toScheme S).obj X) :=
  mem_affineOverTopology_iff etale S R

noncomputable
def zariskiTopology : GrothendieckTopology S.AffineEtale :=
  affineOverZariskiTopology etale S

/-- The Zariski topology on the small affine étale site of `S` is coarser than the affine étale
topology, since a Zariski cover consists of open immersions, which are étale. -/
lemma zariskiTopology_le_topology : zariskiTopology S ≤ topology S :=
  affineOverZariskiTopology_le_affineOverTopology etale S

/-- A single surjective (étale) morphism is a cover in the small affine étale site. -/
lemma generate_singleton_mem_topology {X Y : S.AffineEtale} (f : X ⟶ Y)
    (hf : Function.Surjective ((toScheme S).map f).base) :
    Sieve.generate (Presieve.singleton f) ∈ topology S Y :=
  generate_singleton_mem_affineOverTopology etale S f hf

end AffineEtale

end AlgebraicGeometry.Scheme
