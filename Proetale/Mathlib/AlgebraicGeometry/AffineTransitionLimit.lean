import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.CategoryTheory.Limits.ConstructLimitMap

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {I : Type u} [Category.{u} I] {S : Scheme.{u}} (D : I ⥤ Scheme.{u})
  (t : D ⟶ (Functor.const I).obj S) (c : Cone D) (hc : IsLimit c)

variable [IsCofiltered I]
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ (i : I), CompactSpace (D.obj i)] [∀ (i : I), QuasiSeparatedSpace (D.obj i)]

section

variable (D' : I ⥤ Scheme.{u}) (t' : D' ⟶ (Functor.const I).obj S) (c' : Cone D')
  (hc' : IsLimit c')

variable [∀ {i j} (f : i ⟶ j), IsAffineHom (D'.map f)]
  [∀ (i : I), CompactSpace (D'.obj i)] [∀ (i : I), QuasiSeparatedSpace (D'.obj i)]

omit [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ (i : I), CompactSpace ↥(D.obj i)]
  [∀ (i : I), QuasiSeparatedSpace ↥(D.obj i)] [∀ (i : I), QuasiSeparatedSpace ↥(D'.obj i)] in
include hc' in
/-- If `lim fᵢ` is surjective and `fᵢ` has open image (e.g. if `fᵢ` is étale), then the image of
a deep enough transition map `D'ₖ ⟶ D'ᵢ` is contained in the image of `fᵢ`. In particular, the
base change of `fᵢ` along `D'ₖ ⟶ D'ᵢ` is surjective. Compare [EGA4.3, Thm. 8.10.5 (vi)].

Note that the naive statement "`fₖ` is surjective for all `k ⟶ i` for `i` deep enough" is false
for a general natural transformation `f`: EGA 8.10.5 considers systems induced from a single
morphism by base change. (Counterexample: `I = ℕᵒᵖ`, `D k = 𝔸¹ ∖ {0, …, k}`,
`D' k = 𝔸¹ ∖ {0, …, k - 1}` with `f.app k` the open immersion; no `f.app k` is surjective,
but the limit map is an isomorphism.) -/
lemma exists_range_map_subset_range_app_of_surjective_isLimitMap (f : D ⟶ D') (i : I)
    (hopen : IsOpen (Set.range (f.app i).base))
    (hf : Surjective (IsLimit.map c hc' f)) :
    ∃ (k : I) (fki : k ⟶ i), Set.range (D'.map fki).base ⊆ Set.range (f.app i).base := by
  let U : (D'.obj i).Opens := ⟨Set.range (f.app i).base, hopen⟩
  obtain ⟨k, fki, hk⟩ := exists_map_eq_top D' c' hc' (i := i) U <| by
    rw [TopologicalSpace.Opens.ext_iff]
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf.surj y
    refine ⟨c.π.app i x, ?_⟩
    calc f.app i (c.π.app i x)
        = (c.π.app i ≫ f.app i) x := (Scheme.Hom.comp_apply _ _ _).symm
      _ = (IsLimit.map c hc' f ≫ c'.π.app i) x :=
        (congrArg (fun g : c.pt ⟶ D'.obj i ↦ g x) (IsLimit.map_π c hc' f i)).symm
      _ = c'.π.app i (IsLimit.map c hc' f x) := Scheme.Hom.comp_apply _ _ _
  refine ⟨k, fki, ?_⟩
  rintro _ ⟨z, rfl⟩
  have : z ∈ (D'.map fki ⁻¹ᵁ U : Set (D'.obj k)) := by
    rw [hk]
    trivial
  exact this

end

variable {I' : Type u} [SmallCategory I'] (D' : I' ⥤ Scheme.{u})
  (t' : D' ⟶ (Functor.const I').obj S)
  (c' : Cone D') (hc' : IsLimit c')

variable [IsCofiltered I']

instance {C : Type*} [Category* C] (X : C) : Nonempty (Over X) :=
  ⟨Over.mk (𝟙 X)⟩

instance {C : Type*} [Category* C] (X : C) : Nonempty (Under X) :=
  ⟨Under.mk (𝟙 X)⟩

include hc hc' in
lemma exists_eq_isLimitMap_whisker (f : c.pt ⟶ c'.pt)
    (hf : ∀ (i : I) (i' : I'), c.π.app i ≫ t.app i = f ≫ c'.π.app i' ≫ t'.app i')
    [∀ i, LocallyOfFinitePresentation (t.app i)] [∀ i, LocallyOfFinitePresentation (t'.app i)] :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J) (G : J ⥤ I) (G' : J ⥤ I')
      (_ : G.Initial) (_ : G'.Initial) (g : G ⋙ D ⟶ G' ⋙ D'),
      f = IsLimit.map (c.whisker _) ((Functor.Initial.isLimitWhiskerEquiv _ _).symm hc') g ∧
      (∀ j, g.app j ≫ t'.app _ = t.app _) := by
  obtain ⟨i'⟩ := IsCofiltered.nonempty (C := I')
  obtain ⟨i, g, hi, hg⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation _ t
    (t'.app i') _ hc (f ≫ c'.π.app i') (by ext; simp [hf _ i'])
  let p' : c'.pt ⟶ S :=
    c'.π.app i' ≫ t'.app i'
  have hp' (j' : Over i') : c'.π.app j'.left ≫ t'.app j'.left = p' := by
    simp only [p']
    have h1 := t'.naturality j'.hom
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h1
    have h2 := c'.π.naturality j'.hom
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h2
    rw [h2, Category.assoc, h1]
  let p : c.pt ⟶ S :=
    f ≫ p'
  have hp (j : Over i) : c.π.app j.left ≫ t.app j.left = p := by
    simp only [p, p', hf _ i']
  have hc₀ : IsLimit (Cone.whisker (Over.forget i) c) :=
    (Functor.Initial.isLimitWhiskerEquiv _ _).symm hc
  have hc'₀ : IsLimit (Cone.whisker (Over.forget i') c') :=
    (Functor.Initial.isLimitWhiskerEquiv _ _).symm hc'
  have : IsCofiltered (Over i) := inferInstance
  have (j' : Over i') :
      PreservesColimit (Over.lift (Over.forget i ⋙ D) ((Over.forget i).whiskerLeft t)).op
        (yoneda.obj ((Over.lift (Over.forget i' ⋙ D')
        ((Over.forget i').whiskerLeft t')).obj j')) := by
    apply +allowSynthFailures @Scheme.preservesColimit_yoneda
    · dsimp; infer_instance
    · dsimp; infer_instance
    · dsimp; infer_instance
    · dsimp; infer_instance
  obtain ⟨J, _, _, G, G', _, _, g, hg⟩ := Limits.exists_eq_isLimitMap_of_preservesColimit_yoneda
    (D := Over.lift (Over.forget i ⋙ D) (Functor.whiskerLeft _ t))
    (D' := Over.lift (Over.forget i' ⋙ D') (Functor.whiskerLeft _ t'))
    (c := Over.liftCone _ _ (c.whisker _) p hp)
    (c' := Over.liftCone _ _ (c'.whisker _) p' hp')
    (hc := Over.isLimitLiftCone _ _ _ _ _ hc₀)
    (hc' := Over.isLimitLiftCone _ _ _ _ _ hc'₀)
    (Over.homMk f rfl)
  use J, inferInstance, inferInstance, G ⋙ Over.forget _, G' ⋙ Over.forget _, inferInstance,
    inferInstance
  refine ⟨Functor.whiskerRight g (Over.forget S), ?_, ?_⟩
  · apply ((Functor.Initial.isLimitWhiskerEquiv (G' ⋙ Over.forget i') c').symm hc').hom_ext
    intro j
    rw [IsLimit.map_π]
    have := hg =≫ (Cone.whisker G'
      (Over.liftCone _ ((Over.forget i').whiskerLeft t') (Cone.whisker _ _) _ hp')).π.app j
    rw [IsLimit.map_π] at this
    simpa using congr($(this).left)
  · simp only [Functor.comp_obj, Over.forget_obj, Functor.const_obj_obj, Functor.whiskerRight_app,
      Over.lift_obj, Functor.whiskerLeft_app, Over.forget_map]
    intro j
    simpa using Over.w (g.app j)

end AlgebraicGeometry
