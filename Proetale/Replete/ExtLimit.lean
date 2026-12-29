/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.Product
import Mathlib.CategoryTheory.Adjunction.Additive
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.Coproduct
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Proetale.Mathlib.Algebra.Homology.DerivedCategory.Ext.SequentialLimit
import Proetale.Replete.Abelian

/-!
# `Ext` into sequential limits in replete AB4* abelian categories

Let `A` and `B` be abelian categories, where `B` is replete (`IsReplete B`) with exact countable
products (`HasExactLimitsOfShape (Discrete ℕ) B`), and let `L : A ⥤ B` be an exact functor that
sends injective objects of `A` to `Z'`-acyclic objects of `B`.

We prove the abstract homological algebra results underlying both the continuous cohomology
comparison (BS, Proposition 5.6.2) and the canonical-map Mittag-Leffler limit comparison
(Jannsen's exact sequence in the `lim¹`-free case):

- `CategoryTheory.Abelian.Ext.subsingleton_limit_of_isSplitEpi`: in `B`, the limit of a
  sequential system of `Z'`-acyclic objects with split epimorphic transitions is `Z'`-acyclic.
- `CategoryTheory.Abelian.Ext.nonempty_const_addEquiv_limit`: for any inverse system
  `F : ℕᵒᵖ ⥤ A` with epimorphic transitions, given a natural degree-0 equivalence
  `Hom(ΔZ, F) ≃+ Hom(Z', lim (F ⋙ L))`, we have `Ext^i(ΔZ, F) ≃+ Ext^i(Z', lim (F ⋙ L))`.
- `CategoryTheory.Abelian.Ext.extLimitToLimit` and
  `CategoryTheory.Abelian.Ext.bijective_extLimitToLimit_of_isMittagLeffler`: for any inverse
  system `F : ℕᵒᵖ ⥤ A` with epimorphic transitions, the canonical comparison map
  `Ext^{i+1}(Z', lim (F ⋙ L)) ⟶ lim_n Ext^{i+1}(Z', L(Fₙ))` is bijective whenever the degree-`i`
  level system satisfies the Mittag-Leffler condition.
-/

universe w' w v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite Abelian

/-- For a `ℕ`-indexed family of abelian groups with surjective maps
`f n : G (n + 1) → G n`, the telescope map `(xₙ)ₙ ↦ (xₙ - f n (xₙ₊₁))ₙ` on the product
is surjective. -/
lemma AddCommGroup.surjective_sub_shift {G : ℕ → Type w}
    [∀ n, AddCommGroup (G n)] (f : ∀ n, G (n + 1) →+ G n)
    (hf : ∀ n, Function.Surjective (f n)) :
    Function.Surjective (fun (x : ∀ n, G n) n ↦ x n - f n (x (n + 1))) := by
  intro y
  let x : ∀ n, G n := fun n ↦ Nat.rec 0 (fun m xm ↦ (hf m (xm - y m)).choose) n
  have hx : ∀ n, f n (x (n + 1)) = x n - y n := fun n ↦ (hf n (x n - y n)).choose_spec
  refine ⟨x, funext fun n ↦ ?_⟩
  change x n - f n (x (n + 1)) = y n
  rw [hx n, sub_sub_cancel]

namespace CategoryTheory.Abelian.Ext

section CanonicalMap

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w} B]

section Def

variable (Z' : B) (G : ℕᵒᵖ ⥤ B) [HasLimit G]

/-- The canonical comparison map from the `Ext`-groups into a limit to the limit of the
levelwise `Ext`-groups, induced by the limit projections. -/
noncomputable def extLimitToLimit (m : ℕ) :
    AddCommGrpCat.of (Ext Z' (limit G) m) ⟶ limit (levelSystem Z' G m) :=
  limit.lift _ ((extFunctorObj Z' m).mapCone (limit.cone G))

@[reassoc (attr := simp)]
lemma extLimitToLimit_π (m : ℕ) (k : ℕᵒᵖ) :
    extLimitToLimit Z' G m ≫ limit.π (levelSystem Z' G m) k =
      (extFunctorObj Z' m).map (limit.π G k) :=
  limit.lift_π _ _

variable {Z' G} in
/-- The components of the canonical comparison map are postcomposition with the limit
projections. -/
lemma π_extLimitToLimit_apply (m : ℕ) (k : ℕᵒᵖ) (x : Ext Z' (limit G) m) :
    ConcreteCategory.hom (limit.π (levelSystem Z' G m) k)
      (ConcreteCategory.hom (extLimitToLimit Z' G m) x) =
      x.comp (Ext.mk₀ (limit.π G k)) (add_zero m) :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom (extLimitToLimit_π Z' G m k) x)

variable {Z' G} in
/-- Naturality of the canonical comparison map: postcomposition with `limMap τ`
corresponds to the limit of the levelwise postcompositions. -/
lemma extLimitToLimit_limMap {G' : ℕᵒᵖ ⥤ B} [HasLimit G'] (τ : G ⟶ G')
    (m : ℕ) (x : Ext Z' (limit G) m) :
    ConcreteCategory.hom (limMap (Functor.whiskerRight τ (extFunctorObj Z' m)))
        (ConcreteCategory.hom (extLimitToLimit Z' G m) x) =
      ConcreteCategory.hom (extLimitToLimit Z' G' m)
        (x.comp (Ext.mk₀ (limMap τ)) (add_zero m)) := by
  refine Concrete.limit_ext _ _ _ fun k ↦ ?_
  have h1 : ConcreteCategory.hom (limit.π (G' ⋙ extFunctorObj Z' m) k)
      (ConcreteCategory.hom (limMap (Functor.whiskerRight τ (extFunctorObj Z' m)))
        (ConcreteCategory.hom (extLimitToLimit Z' G m) x)) =
      ConcreteCategory.hom ((Functor.whiskerRight τ (extFunctorObj Z' m)).app k)
        (ConcreteCategory.hom (limit.π (levelSystem Z' G m) k)
          (ConcreteCategory.hom (extLimitToLimit Z' G m) x)) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom
        (limMap_π (Functor.whiskerRight τ (extFunctorObj Z' m)) k) _).trans
        (ConcreteCategory.comp_apply _ _ _))
  have h2 : ConcreteCategory.hom (limit.π (G' ⋙ extFunctorObj Z' m) k)
      (ConcreteCategory.hom (extLimitToLimit Z' G' m)
        (x.comp (Ext.mk₀ (limMap τ)) (add_zero m))) =
      (x.comp (Ext.mk₀ (limMap τ)) (add_zero m)).comp
        (Ext.mk₀ (limit.π G' k)) (add_zero m) :=
    π_extLimitToLimit_apply m k _
  rw [h1, h2, π_extLimitToLimit_apply]
  calc ConcreteCategory.hom ((Functor.whiskerRight τ (extFunctorObj Z' m)).app k)
        (x.comp (Ext.mk₀ (limit.π G k)) (add_zero m))
      = (x.comp (Ext.mk₀ (limit.π G k)) (add_zero m)).comp
          (Ext.mk₀ (τ.app k)) (add_zero m) := rfl
    _ = x.comp ((Ext.mk₀ (limit.π G k)).comp (Ext.mk₀ (τ.app k)) (add_zero 0))
          (add_zero m) := Ext.comp_assoc_of_third_deg_zero _ _ _ _
    _ = x.comp (Ext.mk₀ (limMap τ ≫ limit.π G' k)) (add_zero m) := by
        rw [Ext.mk₀_comp_mk₀, ← limMap_π]
    _ = x.comp ((Ext.mk₀ (limMap τ)).comp (Ext.mk₀ (limit.π G' k)) (add_zero 0))
          (add_zero m) := by rw [Ext.mk₀_comp_mk₀]
    _ = (x.comp (Ext.mk₀ (limMap τ)) (add_zero m)).comp
          (Ext.mk₀ (limit.π G' k)) (add_zero m) :=
        (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- The transition maps of the degree-zero level system of a system with split
epimorphic transition maps are surjective, by composing with the splittings. -/
lemma surjective_transition_levelSystem_of_isSplitEpi (G : ℕᵒᵖ ⥤ B)
    (hG : ∀ n, IsSplitEpi (SequentialSystem.transition G n)) (n : ℕ) :
    Function.Surjective (ConcreteCategory.hom
      (SequentialSystem.transition (levelSystem Z' G 0) n)) := by
  obtain ⟨σ⟩ := (hG n).exists_splitEpi
  intro y
  refine ⟨y.comp (Ext.mk₀ σ.section_) (add_zero 0), ?_⟩
  have h1 : ConcreteCategory.hom (SequentialSystem.transition (levelSystem Z' G 0) n)
      (y.comp (Ext.mk₀ σ.section_) (add_zero 0)) =
      (y.comp (Ext.mk₀ σ.section_) (add_zero 0)).comp
        (Ext.mk₀ (SequentialSystem.transition G n)) (add_zero 0) := rfl
  rw [h1, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, σ.id, Ext.comp_mk₀_id]

end Def

section Zero

variable (Z' : B) (G : ℕᵒᵖ ⥤ B) [HasLimit G]

/-- **In degree `0`, the canonical comparison map is bijective**: a compatible family of
morphisms `Z' ⟶ Gₙ` is the same as a morphism into the limit. -/
lemma bijective_extLimitToLimit_zero :
    Function.Bijective (ConcreteCategory.hom (extLimitToLimit Z' G 0)) := by
  constructor
  · intro x y hxy
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective Z' (limit G)).2 x
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective Z' (limit G)).2 y
    suffices h : φ = ψ by rw [h]
    apply limit.hom_ext
    intro k
    apply (Ext.mk₀_bijective Z' (G.obj k)).1
    have hk := congrArg (ConcreteCategory.hom (limit.π (levelSystem Z' G 0) k)) hxy
    rw [π_extLimitToLimit_apply, π_extLimitToLimit_apply, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀] at hk
    exact hk
  · intro t
    set φ : ∀ k : ℕᵒᵖ, Z' ⟶ G.obj k := fun k ↦
      Ext.homEquiv₀ (ConcreteCategory.hom (limit.π (levelSystem Z' G 0) k) t)
    have hmk : ∀ k : ℕᵒᵖ, Ext.mk₀ (φ k) =
        ConcreteCategory.hom (limit.π (levelSystem Z' G 0) k) t := fun k ↦
      Ext.homEquiv₀.symm_apply_apply _
    have hφ : ∀ {k k' : ℕᵒᵖ} (f : k ⟶ k'), φ k ≫ G.map f = φ k' := by
      intro k k' f
      apply (Ext.mk₀_bijective Z' (G.obj k')).1
      have hw := ConcreteCategory.congr_hom (limit.w (levelSystem Z' G 0) f) t
      calc Ext.mk₀ (φ k ≫ G.map f)
          = (Ext.mk₀ (φ k)).comp (Ext.mk₀ (G.map f)) (add_zero 0) :=
            (Ext.mk₀_comp_mk₀ _ _).symm
        _ = ConcreteCategory.hom ((levelSystem Z' G 0).map f)
              (ConcreteCategory.hom (limit.π (levelSystem Z' G 0) k) t) := by
            rw [hmk k]; rfl
        _ = ConcreteCategory.hom (limit.π (levelSystem Z' G 0) k ≫
              (levelSystem Z' G 0).map f) t := (ConcreteCategory.comp_apply _ _ _).symm
        _ = ConcreteCategory.hom (limit.π (levelSystem Z' G 0) k') t := hw
        _ = Ext.mk₀ (φ k') := (hmk k').symm
    refine ⟨Ext.mk₀ (limit.lift G
      { pt := Z'
        π := { app := φ, naturality := fun k k' f ↦ by simpa using (hφ f).symm } }), ?_⟩
    refine Concrete.limit_ext _ _ _ fun k ↦ ?_
    rw [π_extLimitToLimit_apply, Ext.mk₀_comp_mk₀, limit.lift_π]
    exact hmk k

end Zero

section Delta

variable [HasLimitsOfShape ℕᵒᵖ B]

variable (Z' : B) {T : ShortComplex (ℕᵒᵖ ⥤ B)}

/-- The limit projections constitute a morphism of short complexes from the limit
sequence to each level sequence. -/
noncomputable def limitπShortComplexHom (T : ShortComplex (ℕᵒᵖ ⥤ B)) (k : ℕᵒᵖ) :
    T.map lim ⟶ T.map ((evaluation ℕᵒᵖ B).obj k) :=
  ShortComplex.homMk (limit.π T.X₁ k) (limit.π T.X₂ k) (limit.π T.X₃ k)
    (limMap_π T.f k).symm (limMap_π T.g k).symm

/-- **The canonical comparison map intertwines the connecting maps**: for a short exact
sequence `T` of inverse systems which is levelwise short exact and whose limit sequence
is short exact, postcomposition with the extension class of the limit sequence followed
by the canonical comparison map agrees with the canonical comparison map followed by
the limit of the levelwise connecting maps. -/
lemma extLimitToLimit_levelDelta
    (hTk : ∀ k : ℕᵒᵖ, (T.map ((evaluation ℕᵒᵖ B).obj k)).ShortExact)
    (hTL : (T.map lim).ShortExact) (m : ℕ) (x : Ext Z' (limit T.X₃) m) :
    ConcreteCategory.hom (limMap (levelDelta Z' hTk m))
        (ConcreteCategory.hom (extLimitToLimit Z' T.X₃ m) x) =
      ConcreteCategory.hom (extLimitToLimit Z' T.X₁ (m + 1))
        (x.comp hTL.extClass rfl) := by
  refine Concrete.limit_ext _ _ _ fun k ↦ ?_
  have h1 : ConcreteCategory.hom (limit.π (levelSystem Z' T.X₁ (m + 1)) k)
      (ConcreteCategory.hom (limMap (levelDelta Z' hTk m))
        (ConcreteCategory.hom (extLimitToLimit Z' T.X₃ m) x)) =
      ConcreteCategory.hom ((levelDelta Z' hTk m).app k)
        (ConcreteCategory.hom (limit.π (levelSystem Z' T.X₃ m) k)
          (ConcreteCategory.hom (extLimitToLimit Z' T.X₃ m) x)) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom (limMap_π (levelDelta Z' hTk m) k) _).trans
        (ConcreteCategory.comp_apply _ _ _))
  have hnat : hTL.extClass.comp (Ext.mk₀ (limit.π T.X₁ k)) (add_zero 1) =
      (Ext.mk₀ (limit.π T.X₃ k)).comp (hTk k).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hTL (hTk k) (limitπShortComplexHom T k)
  rw [h1, π_extLimitToLimit_apply, π_extLimitToLimit_apply]
  calc ConcreteCategory.hom ((levelDelta Z' hTk m).app k)
        (x.comp (Ext.mk₀ (limit.π T.X₃ k)) (add_zero m))
      = (x.comp (Ext.mk₀ (limit.π T.X₃ k)) (add_zero m)).comp (hTk k).extClass rfl := rfl
    _ = x.comp ((Ext.mk₀ (limit.π T.X₃ k)).comp (hTk k).extClass (zero_add 1)) rfl :=
        Ext.comp_assoc_of_second_deg_zero _ _ _ _
    _ = x.comp (hTL.extClass.comp (Ext.mk₀ (limit.π T.X₁ k)) (add_zero 1)) rfl := by
        rw [hnat]
    _ = (x.comp hTL.extClass rfl).comp (Ext.mk₀ (limit.π T.X₁ k)) (add_zero (m + 1)) :=
        (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

end Delta

end CanonicalMap

section Acyclicity

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w} B] [EnoughInjectives B]
variable [HasLimitsOfShape ℕᵒᵖ B] [HasProductsOfShape ℕ B]
variable [IsReplete B] [HasExactLimitsOfShape (Discrete ℕ) B]

/-- In any replete abelian category with exact countable products, the limit of an inverse
system of `Z'`-acyclic objects with split epimorphic transition maps is `Z'`-acyclic. -/
theorem subsingleton_limit_of_isSplitEpi (Z' : B) (G : ℕᵒᵖ ⥤ B)
    (hsplit : ∀ n, IsSplitEpi (SequentialSystem.transition G n))
    (hacyc : ∀ (k : ℕᵒᵖ) (q : ℕ), 0 < q → Subsingleton (Ext Z' (G.obj k) q)) :
    ∀ q, 0 < q → Subsingleton (Ext Z' (limit G) q) := by
  have hepi : ∀ n, Epi (SequentialSystem.transition G n) := fun n ↦
    haveI := hsplit n
    inferInstance
  have hML := IsReplete.shortExact_telescope G hepi
  have hprod : ∀ q, 0 < q → Subsingleton (Ext Z' (∏ᶜ fun n : ℕ ↦ G.obj (op n)) q) :=
    Ext.subsingleton_pi Z' (fun n : ℕ ↦ G.obj (op n)) (fun n q hq ↦ hacyc (op n) q hq)
  have hsurj : ∀ s : Z' ⟶ ∏ᶜ fun n : ℕ ↦ G.obj (op n),
      ∃ t : Z' ⟶ ∏ᶜ fun n : ℕ ↦ G.obj (op n), t ≫ SequentialSystem.telescope G = s := by
    intro s
    obtain ⟨x, hx⟩ := AddCommGroup.surjective_sub_shift
      (G := fun n : ℕ ↦ (Z' ⟶ G.obj (op n)))
      (fun n ↦ Preadditive.rightComp Z' (SequentialSystem.transition G n))
      (fun n u ↦ by
        have := hsplit n
        refine ⟨u ≫ section_ (SequentialSystem.transition G n), ?_⟩
        change (u ≫ section_ (SequentialSystem.transition G n)) ≫
          SequentialSystem.transition G n = u
        rw [Category.assoc, IsSplitEpi.id, Category.comp_id])
      (fun n ↦ s ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n)
    refine ⟨Pi.lift x, Pi.hom_ext _ _ fun n ↦ ?_⟩
    have hn : x n - x (n + 1) ≫ SequentialSystem.transition G n =
        s ≫ Pi.π (fun m : ℕ ↦ G.obj (op m)) n := congrFun hx n
    rw [← hn]
    simp [SequentialSystem.telescope, Preadditive.comp_sub]
  exact Ext.subsingleton_x₁_of_shortExact hML Z' hsurj hprod hprod

end Acyclicity

section HomEquiv

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasLimitsOfShape ℕᵒᵖ B]
variable (L : A ⥤ B) [L.Additive]

/-- Natural degree-0 identification `Hom(ΔZ, F) ≃+ Hom(Z', lim (F ⋙ L))` induced by a
fully faithful additive functor `L : A ⥤ B` together with an isomorphism `e : L.obj Z ≅ Z'`. -/
noncomputable def homEquivLimOfFullyFaithful (hL : L.FullyFaithful) {Z : A} {Z' : B}
    (e : L.obj Z ≅ Z') (F : ℕᵒᵖ ⥤ A) :
    ((Functor.const ℕᵒᵖ).obj Z ⟶ F) ≃+ (Z' ⟶ limit (F ⋙ L)) :=
  haveI : (Functor.const ℕᵒᵖ : B ⥤ ℕᵒᵖ ⥤ B).Additive := {}
  let ePre : ((Functor.const ℕᵒᵖ).obj Z ⋙ L ⟶ F ⋙ L) ≃+
      ((Functor.const ℕᵒᵖ).obj Z' ⟶ F ⋙ L) :=
    let eConst : (Functor.const ℕᵒᵖ).obj Z ⋙ L ≅ (Functor.const ℕᵒᵖ).obj Z' :=
      Functor.constComp ℕᵒᵖ Z L ≪≫ (Functor.const ℕᵒᵖ).mapIso e
    { toFun f := eConst.inv ≫ f
      invFun g := eConst.hom ≫ g
      left_inv f := Iso.hom_inv_id_assoc eConst f
      right_inv g := Iso.inv_hom_id_assoc eConst g
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _ }
  let eWhisk : ((Functor.const ℕᵒᵖ).obj Z ⟶ F) ≃+
      ((Functor.const ℕᵒᵖ).obj Z ⋙ L ⟶ F ⋙ L) :=
    AddEquiv.mk' (hL.whiskeringRight ℕᵒᵖ).homEquiv
      fun _ _ ↦ ((Functor.whiskeringRight ℕᵒᵖ A B).obj L).map_add
  eWhisk.trans (ePre.trans (constLimAdj.homAddEquiv Z' (F ⋙ L)))

lemma homEquivLimOfFullyFaithful_naturality (hL : L.FullyFaithful) {Z : A} {Z' : B}
    (e : L.obj Z ≅ Z') {F G : ℕᵒᵖ ⥤ A} (τ : F ⟶ G) (φ : (Functor.const ℕᵒᵖ).obj Z ⟶ F) :
    homEquivLimOfFullyFaithful L hL e G (φ ≫ τ) =
      homEquivLimOfFullyFaithful L hL e F φ ≫ limMap (Functor.whiskerRight τ L) := by
  have : (Functor.const ℕᵒᵖ : B ⥤ ℕᵒᵖ ⥤ B).Additive := {}
  have h1 : Functor.whiskerRight (φ ≫ τ) L =
      Functor.whiskerRight φ L ≫ Functor.whiskerRight τ L :=
    ((Functor.whiskeringRight ℕᵒᵖ A B).obj L).map_comp φ τ
  have h2 :
      ((Functor.constComp ℕᵒᵖ Z L ≪≫ (Functor.const ℕᵒᵖ).mapIso e).inv ≫
          Functor.whiskerRight (φ ≫ τ) L) =
      ((Functor.constComp ℕᵒᵖ Z L ≪≫ (Functor.const ℕᵒᵖ).mapIso e).inv ≫
          Functor.whiskerRight φ L) ≫ Functor.whiskerRight τ L := by
    rw [h1, Category.assoc]
  change constLimAdj.homAddEquiv Z' (G ⋙ L)
      ((Functor.constComp ℕᵒᵖ Z L ≪≫ (Functor.const ℕᵒᵖ).mapIso e).inv ≫
        Functor.whiskerRight (φ ≫ τ) L) =
    constLimAdj.homAddEquiv Z' (F ⋙ L)
      ((Functor.constComp ℕᵒᵖ Z L ≪≫ (Functor.const ℕᵒᵖ).mapIso e).inv ≫
        Functor.whiskerRight φ L) ≫ lim.map (Functor.whiskerRight τ L)
  rw [h2]
  exact constLimAdj.homEquiv_naturality_right _ _

end HomEquiv

section Comparisons

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [EnoughInjectives A] [HasProductsOfShape ℕ A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w} B] [EnoughInjectives B]
variable [HasLimitsOfShape ℕᵒᵖ B] [HasProductsOfShape ℕ B]
variable [IsReplete B] [HasExactLimitsOfShape (Discrete ℕ) B]
variable (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Helper: given an inverse system `F : ℕᵒᵖ ⥤ A` with epimorphic transitions, its injective
embedding `0 → F → I → Q → 0` whiskered by `L` is levelwise short exact, its limit is short
exact, `L(I)` has split epimorphic transitions and `Z'`-acyclic levels/limit, and `Q` has
epimorphic transitions. -/
private lemma shift_setup (Z' : B)
    (hacyc : ∀ (I : A) [Injective I] (q : ℕ), 0 < q → Subsingleton (Ext Z' (L.obj I) q))
    (F : ℕᵒᵖ ⥤ A) (hF : ∀ n, Epi (SequentialSystem.transition F n)) :
    let SC : ShortComplex (ℕᵒᵖ ⥤ A) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    let T : ShortComplex (ℕᵒᵖ ⥤ B) :=
      SC.map ((Functor.whiskeringRight ℕᵒᵖ A B).obj L)
    SC.ShortExact ∧
    (∀ k : ℕᵒᵖ, (T.map ((evaluation ℕᵒᵖ B).obj k)).ShortExact) ∧
    (T.map lim).ShortExact ∧
    (∀ n, IsSplitEpi (SequentialSystem.transition T.X₂ n)) ∧
    (∀ (k : ℕᵒᵖ) (q : ℕ), Subsingleton (Ext Z' (T.X₂.obj k) (q + 1))) ∧
    (∀ q, 0 < q → Subsingleton (Ext Z' (limit T.X₂) q)) ∧
    (∀ n, Epi (SequentialSystem.transition SC.X₃ n)) := by
  let SC : ShortComplex (ℕᵒᵖ ⥤ A) :=
    ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  have hSC : SC.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hinj : Injective SC.X₂ := inferInstanceAs (Injective (Injective.under F))
  let T : ShortComplex (ℕᵒᵖ ⥤ B) := SC.map ((Functor.whiskeringRight ℕᵒᵖ A B).obj L)
  have hTk : ∀ k : ℕᵒᵖ, (T.map ((evaluation ℕᵒᵖ B).obj k)).ShortExact := by
    intro k
    have : PreservesFiniteLimits ((evaluation ℕᵒᵖ A).obj k) := ⟨fun _ _ _ ↦ inferInstance⟩
    have : PreservesFiniteColimits ((evaluation ℕᵒᵖ A).obj k) := ⟨fun _ _ _ ↦ inferInstance⟩
    have := comp_preservesFiniteLimits ((evaluation ℕᵒᵖ A).obj k) L
    have := comp_preservesFiniteColimits ((evaluation ℕᵒᵖ A).obj k) L
    exact hSC.map_of_exact ((evaluation ℕᵒᵖ A).obj k ⋙ L)
  have hX₁ : ∀ n, Epi (SequentialSystem.transition T.X₁ n) :=
    SequentialSystem.epi_transition_whisker L hF
  have hTL : (T.map lim).ShortExact := IsReplete.shortExact_limMap hTk hX₁
  have hsplit : ∀ n, IsSplitEpi (SequentialSystem.transition T.X₂ n) := fun n ↦ by
    have := SequentialSystem.isSplitEpi_transition_of_injective SC.X₂ n
    exact inferInstanceAs (IsSplitEpi (L.map (SequentialSystem.transition SC.X₂ n)))
  have hsubk : ∀ (k : ℕᵒᵖ) (q : ℕ), Subsingleton (Ext Z' (T.X₂.obj k) (q + 1)) := by
    intro k q
    have : Injective (SC.X₂.obj k) := SequentialSystem.injective_obj_of_injective SC.X₂ k.unop
    exact hacyc (SC.X₂.obj k) (q + 1) q.succ_pos
  have h₂lim : ∀ q, 0 < q → Subsingleton (Ext Z' (limit T.X₂) q) :=
    subsingleton_limit_of_isSplitEpi Z' T.X₂ hsplit fun k q hq ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq).symm⟩
      exact hsubk k m
  have hQepi : ∀ n, Epi (SequentialSystem.transition SC.X₃ n) := by
    have hIepi : ∀ n, Epi (SequentialSystem.transition SC.X₂ n) := fun n ↦
      haveI := SequentialSystem.isSplitEpi_transition_of_injective SC.X₂ n
      inferInstanceAs (Epi (SequentialSystem.transition SC.X₂ n))
    have : Epi SC.g := inferInstanceAs (Epi (cokernel.π (Injective.ι F)))
    exact SequentialSystem.epi_transition_of_epi_app SC.g (fun k ↦ inferInstance) hIepi
  exact ⟨hSC, hTk, hTL, hsplit, hsubk, h₂lim, hQepi⟩

/-- **Abstract continuous cohomology comparison** (generalizing BS, Proposition 5.6.2):
for any exact functor `L : A ⥤ B` into a replete AB4* abelian category `B` sending injectives
of `A` to `Z'`-acyclic objects of `B`, and any natural degree-0 equivalence
`Hom(ΔZ, F) ≃+ Hom(Z', lim (F ⋙ L))`, we obtain
`Ext^i(ΔZ, F) ≃+ Ext^i(Z', lim (F ⋙ L))` for every inverse system `F` with epimorphic
transition maps and every `i : ℕ`. -/
theorem nonempty_const_addEquiv_limit [HasExt.{w'} (ℕᵒᵖ ⥤ A)]
    (Z : A) (Z' : B)
    (e₀ : ∀ (F : ℕᵒᵖ ⥤ A), ((Functor.const ℕᵒᵖ).obj Z ⟶ F) ≃+ (Z' ⟶ limit (F ⋙ L)))
    (he₀ : ∀ {F G : ℕᵒᵖ ⥤ A} (τ : F ⟶ G) (φ : (Functor.const ℕᵒᵖ).obj Z ⟶ F),
      e₀ G (φ ≫ τ) = e₀ F φ ≫ limMap (Functor.whiskerRight τ L))
    (hacyc : ∀ (I : A) [Injective I] (q : ℕ), 0 < q → Subsingleton (Ext Z' (L.obj I) q))
    (F : ℕᵒᵖ ⥤ A) (hF : ∀ n, Epi (SequentialSystem.transition F n)) (i : ℕ) :
    Nonempty (Ext ((Functor.const ℕᵒᵖ).obj Z) F i ≃+ Ext Z' (limit (F ⋙ L)) i) := by
  induction i using Nat.strong_induction_on generalizing F with
  | _ i IH =>
    obtain _ | i := i
    · exact ⟨Ext.addEquiv₀.trans ((e₀ F).trans Ext.addEquiv₀.symm)⟩
    · let SC : ShortComplex (ℕᵒᵖ ⥤ A) :=
        ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
      obtain ⟨hSC, _, hTL, _, _, h₂lim, hQepi⟩ := shift_setup L Z' hacyc F hF
      have hinj : Injective SC.X₂ := inferInstanceAs (Injective (Injective.under F))
      have h₂cont : ∀ q : ℕ, Subsingleton (Ext ((Functor.const ℕᵒᵖ).obj Z) SC.X₂ (q + 1)) :=
        fun q ↦ Ext.subsingleton_of_injective _ _ q
      obtain _ | i := i
      · exact ⟨Ext.oneEquivOfHomEquiv hSC ((Functor.const ℕᵒᵖ).obj Z) hTL Z'
          (e₀ SC.X₂) (e₀ SC.X₃) (fun t ↦ he₀ SC.g t) (h₂cont 0) (h₂lim 1 one_pos)⟩
      · obtain ⟨e⟩ := IH (i + 1) (by omega) SC.X₃ hQepi
        exact ⟨((Ext.connectingEquiv hSC ((Functor.const ℕᵒᵖ).obj Z) i
            (h₂cont i) (h₂cont (i + 1))).symm.trans e).trans
          (Ext.connectingEquiv hTL Z' i
            (h₂lim (i + 1) i.succ_pos) (h₂lim (i + 2) (by omega)))⟩

/-- **Abstract continuous cohomology comparison for a fully faithful exact functor**
(Regime-2-compatible): given a fully faithful exact additive functor `L : A ⥤ B` into a
replete AB4* abelian category `B` with `e : L.obj Z ≅ Z'` that induces bijections on positive
`Ext`-groups out of `Z`, we obtain `Ext^i(ΔZ, F) ≃+ Ext^i(Z', lim (F ⋙ L))` for every inverse
system `F` with epimorphic transition maps. -/
theorem nonempty_const_addEquiv_limit_of_fullyFaithful [HasExt.{w} A] [HasExt.{w'} (ℕᵒᵖ ⥤ A)]
    (hL : L.FullyFaithful) {Z : A} {Z' : B} (e : L.obj Z ≅ Z')
    (hbij : ∀ (K : A) (q : ℕ), Function.Bijective (L.mapExtAddHom Z K (q + 1)))
    (F : ℕᵒᵖ ⥤ A) (hF : ∀ n, Epi (SequentialSystem.transition F n)) (i : ℕ) :
    Nonempty (Ext ((Functor.const ℕᵒᵖ).obj Z) F i ≃+ Ext Z' (limit (F ⋙ L)) i) :=
  nonempty_const_addEquiv_limit L Z Z'
    (homEquivLimOfFullyFaithful L hL e)
    (fun τ φ ↦ homEquivLimOfFullyFaithful_naturality L hL e τ φ)
    (fun K _ q hq ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq).symm⟩
      have h1 : Subsingleton (Ext Z K (m + 1)) := Ext.subsingleton_of_injective _ _ m
      have h2 : Subsingleton (Ext (L.obj Z) (L.obj K) (m + 1)) :=
        (AddEquiv.ofBijective (L.mapExtAddHom Z K (m + 1)) (hbij K m)).symm.toEquiv.subsingleton
      exact Ext.subsingleton_of_iso e (m + 1) h2)
    F hF i

private lemma bijective_extLimitToLimit_one (Z' : B)
    (hacyc : ∀ (I : A) [Injective I] (q : ℕ), 0 < q → Subsingleton (Ext Z' (L.obj I) q))
    (F : ℕᵒᵖ ⥤ A) (hF : ∀ n, Epi (SequentialSystem.transition F n))
    (hML : (((F ⋙ L) ⋙ extFunctorObj Z' 0) ⋙
      CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler) :
    Function.Bijective (ConcreteCategory.hom (extLimitToLimit Z' (F ⋙ L) 1)) := by
  let SC : ShortComplex (ℕᵒᵖ ⥤ A) :=
    ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  let T : ShortComplex (ℕᵒᵖ ⥤ B) := SC.map ((Functor.whiskeringRight ℕᵒᵖ A B).obj L)
  obtain ⟨_, hTk, hTL, hsplit, hsubk, h₂lim, _⟩ := shift_setup L Z' hacyc F hF
  obtain ⟨hsurjL, hexactL⟩ := Ext.surjective_limMap_and_exact
    (Functor.whiskerRight T.g (extFunctorObj Z' 0))
    (Ext.levelDelta Z' hTk 0)
    (Ext.levelDelta_comp_app_zero Z' hTk 0)
    (Ext.exists_of_levelDelta_app_eq_zero Z' hTk 0)
    (fun k ↦ Ext.surjective_levelDelta_app Z' hTk 0 k (hsubk k 0))
    (Ext.surjective_transition_levelSystem_of_isSplitEpi Z' T.X₂ hsplit)
    (Ext.exists_transition_preimage_ker Z' hTk hML)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro ξ hξ
    obtain ⟨s, rfl⟩ := Ext.deltaZero_surjective hTL Z' (h₂lim 1 one_pos) ξ
    rw [Ext.deltaZero_apply] at hξ
    have h0 : ConcreteCategory.hom (limMap (Ext.levelDelta Z' hTk 0))
        (ConcreteCategory.hom (extLimitToLimit Z' T.X₃ 0) (Ext.mk₀ s)) = 0 := by
      rw [extLimitToLimit_levelDelta Z' hTk hTL 0 (Ext.mk₀ s)]
      exact hξ
    obtain ⟨b, hb⟩ := hexactL _ h0
    obtain ⟨w', hw'⟩ := (bijective_extLimitToLimit_zero Z' T.X₂).2 b
    obtain ⟨w, rfl⟩ := (Ext.mk₀_bijective Z' (limit T.X₂)).2 w'
    rw [← hw', extLimitToLimit_limMap T.g 0 (Ext.mk₀ w), Ext.mk₀_comp_mk₀] at hb
    have hs : w ≫ limMap T.g = s :=
      (Ext.mk₀_bijective _ _).1 ((bijective_extLimitToLimit_zero Z' T.X₃).1 hb)
    exact (Ext.deltaZero_apply_eq_zero_iff hTL _ s).2 ⟨w, hs⟩
  · intro t
    obtain ⟨c, hc⟩ := hsurjL t
    obtain ⟨x, hx⟩ := (bijective_extLimitToLimit_zero Z' T.X₃).2 c
    refine ⟨x.comp hTL.extClass rfl, ?_⟩
    exact Eq.trans (extLimitToLimit_levelDelta Z' hTk hTL 0 x).symm
      (Eq.trans (congrArg (ConcreteCategory.hom (limMap (Ext.levelDelta Z' hTk 0))) hx) hc)

/-- **Abstract canonical-map limit comparison** (Jannsen's `lim¹`-free theorem for any exact
functor `L : A ⥤ B` into a replete AB4* abelian category `B` sending injectives of `A` to
`Z'`-acyclic objects of `B`): for an inverse system `F : ℕᵒᵖ ⥤ A` with epimorphic transition
maps, the canonical comparison map `Ext^{i+1}(Z', lim (F ⋙ L)) ⟶ lim_n Ext^{i+1}(Z', L(Fₙ))`
is bijective whenever the degree-`i` level system satisfies the Mittag-Leffler condition. -/
theorem bijective_extLimitToLimit_of_isMittagLeffler (Z' : B)
    (hacyc : ∀ (I : A) [Injective I] (q : ℕ), 0 < q → Subsingleton (Ext Z' (L.obj I) q))
    (F : ℕᵒᵖ ⥤ A) (hF : ∀ n, Epi (SequentialSystem.transition F n)) (i : ℕ)
    (hML : (((F ⋙ L) ⋙ extFunctorObj Z' i) ⋙
      CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler) :
    Function.Bijective (ConcreteCategory.hom (extLimitToLimit Z' (F ⋙ L) (i + 1))) := by
  induction i generalizing F with
  | zero => exact bijective_extLimitToLimit_one L Z' hacyc F hF hML
  | succ i IH =>
    let SC : ShortComplex (ℕᵒᵖ ⥤ A) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    let T : ShortComplex (ℕᵒᵖ ⥤ B) := SC.map ((Functor.whiskeringRight ℕᵒᵖ A B).obj L)
    obtain ⟨_, hTk, hTL, hsplit, hsubk, h₂lim, hQepi⟩ := shift_setup L Z' hacyc F hF
    have hMLQ : (Ext.levelSystem Z' T.X₃ i ⋙
        CategoryTheory.forget AddCommGrpCat.{w}).IsMittagLeffler := by
      obtain _ | j := i
      · exact Ext.isMittagLeffler_of_exact
          (Functor.whiskerRight T.g (extFunctorObj Z' 0))
          (Ext.levelDelta Z' hTk 0)
          (Ext.exists_of_levelDelta_app_eq_zero Z' hTk 0)
          (fun k ↦ Ext.surjective_levelDelta_app Z' hTk 0 k (hsubk k 0))
          (Ext.surjective_transition_levelSystem_of_isSplitEpi Z' T.X₂ hsplit)
          hML
      · exact Ext.isMittagLeffler_forget_of_app_bijective
          (Ext.levelDelta Z' hTk (j + 1))
          (fun k ↦ ⟨Ext.injective_levelDelta_app Z' hTk j k (hsubk k j),
            Ext.surjective_levelDelta_app Z' hTk (j + 1) k (hsubk k (j + 1))⟩)
          hML
    have hbij3 := IH SC.X₃ hQepi hMLQ
    have hconn : Function.Bijective (fun x : Ext Z' (limit T.X₃) (i + 1) ↦
        x.comp hTL.extClass rfl) :=
      (Ext.connectingEquiv hTL Z' i
        (h₂lim (i + 1) i.succ_pos) (h₂lim (i + 2) (by omega))).bijective
    have : ∀ k, IsIso ((Ext.levelDelta Z' hTk (i + 1)).app k) := by
      intro k
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨Ext.injective_levelDelta_app Z' hTk i k (hsubk k i),
        Ext.surjective_levelDelta_app Z' hTk (i + 1) k (hsubk k (i + 1))⟩
    have : IsIso (Ext.levelDelta Z' hTk (i + 1)) := NatIso.isIso_of_isIso_app _
    have hlimδ : Function.Bijective (ConcreteCategory.hom
        (limMap (Ext.levelDelta Z' hTk (i + 1)))) :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    have hsq : (ConcreteCategory.hom (extLimitToLimit Z' T.X₁ (i + 2))) ∘
        (fun x : Ext Z' (limit T.X₃) (i + 1) ↦ x.comp hTL.extClass rfl) =
        (ConcreteCategory.hom (limMap (Ext.levelDelta Z' hTk (i + 1)))) ∘
        (ConcreteCategory.hom (extLimitToLimit Z' T.X₃ (i + 1))) :=
      funext fun x ↦ (extLimitToLimit_levelDelta Z' hTk hTL (i + 1) x).symm
    have hcomp : Function.Bijective ((ConcreteCategory.hom
        (extLimitToLimit Z' T.X₁ (i + 2))) ∘
        (fun x : Ext Z' (limit T.X₃) (i + 1) ↦ x.comp hTL.extClass rfl)) := by
      rw [hsq]
      exact hlimδ.comp hbij3
    exact (Function.Bijective.of_comp_iff _ hconn).mp hcomp

end Comparisons

end CategoryTheory.Abelian.Ext
