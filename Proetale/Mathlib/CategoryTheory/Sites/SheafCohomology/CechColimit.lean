/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.CategoryTheory.Sites.SheafCohomology.CechResolution
import Proetale.Mathlib.CategoryTheory.Sites.SheafCohomology.LocallyVanish

/-!
# Čech differentials on sections and Čech nerve data

This file translates between morphisms out of the free abelian Čech complex
`cechFree J f` and the alternating-sum Čech differential on sections `cechPresheafD`,
shows that positive-degree Čech cocycles of injective sheaves are coboundaries
(`exists_cechPresheafD_eq`), and introduces `IsCechNerveAt g n P` to track explicit
wide-pullback data inductively along binary pullbacks.
-/

universe w₂ w₁ w v u

open CategoryTheory Limits Opposite Abelian AlgebraicTopology

open scoped Simplicial

namespace AddCommGrpCat

lemma hom_zsmul_apply {M N : AddCommGrpCat.{w}} (z : ℤ) (f : M ⟶ N) (x : M) :
    (z • f) x = z • f x :=
  rfl

lemma hom_sum_apply {M N : AddCommGrpCat.{w}} {ι : Type*} (s : Finset ι)
    (f : ι → (M ⟶ N)) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact hom_add_apply _ _ _

end AddCommGrpCat

namespace CategoryTheory

/-! ### Translation between morphisms out of free abelian sheaves and sections -/

section SectionsTranslation

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max w v}]

/-- Every morphism out of a free abelian sheaf corresponds, under
`freeAbelianSheafHomEquiv`, to the value of its component at `U` on the canonical
generating section. -/
lemma freeAbelianSheafHomEquiv_eq_app {U : C} {F : Sheaf J AddCommGrpCat.{max w v}}
    (φ : (freeAbelianSheafFunctor.{w} J).obj U ⟶ F) :
    freeAbelianSheafHomEquiv φ =
      φ.hom.app (op U)
        (freeAbelianSheafHomEquiv (𝟙 ((freeAbelianSheafFunctor.{w} J).obj U))) := by
  conv_lhs => rw [← Category.id_comp φ]
  exact freeAbelianSheafHomEquiv_naturality_right _ _

lemma freeAbelianSheafHomEquiv_zero {U : C} {F : Sheaf J AddCommGrpCat.{max w v}} :
    freeAbelianSheafHomEquiv (0 : (freeAbelianSheafFunctor.{w} J).obj U ⟶ F) =
      (0 : F.obj.obj (op U)) := by
  rw [freeAbelianSheafHomEquiv_eq_app]
  have h0 : (0 : (freeAbelianSheafFunctor.{w} J).obj U ⟶ F).hom = 0 := rfl
  rw [h0, NatTrans.app_zero]
  rfl

lemma freeAbelianSheafHomEquiv_sum {U : C} {F : Sheaf J AddCommGrpCat.{max w v}}
    {ι : Type*} (s : Finset ι) (φ : ι → ((freeAbelianSheafFunctor.{w} J).obj U ⟶ F)) :
    freeAbelianSheafHomEquiv (∑ i ∈ s, φ i) =
      ∑ i ∈ s, freeAbelianSheafHomEquiv (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using freeAbelianSheafHomEquiv_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rw [freeAbelianSheafHomEquiv_eq_app, freeAbelianSheafHomEquiv_eq_app (φ i),
      freeAbelianSheafHomEquiv_eq_app (∑ j ∈ s, φ j), Sheaf.Hom.add_app]
    exact AddCommGrpCat.hom_add_apply _ _ _

lemma freeAbelianSheafHomEquiv_zsmul {U : C} {F : Sheaf J AddCommGrpCat.{max w v}}
    (z : ℤ) (φ : (freeAbelianSheafFunctor.{w} J).obj U ⟶ F) :
    freeAbelianSheafHomEquiv (z • φ) = z • freeAbelianSheafHomEquiv φ := by
  rw [freeAbelianSheafHomEquiv_eq_app, freeAbelianSheafHomEquiv_eq_app φ]
  have h : (z • φ).hom = z • φ.hom := rfl
  rw [h, NatTrans.app_zsmul]
  exact AddCommGrpCat.hom_zsmul_apply _ _ _

variable [HasFiniteWidePullbacks C]

/-- The Čech differential of free abelian sheaves is the alternating sum of the images of
the face maps of the Čech nerve. -/
lemma cechFreeD_eq {U V : C} (f : V ⟶ U) (n : ℕ) :
    cechFreeD.{w} J f n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (freeAbelianSheafFunctor.{w} J).map ((Arrow.mk f).cechNerve.δ i) := by
  have h1 : cechFreeD.{w} J f n =
      (presheafToSheaf J AddCommGrpCat.{max w v}).map
        ((cechFreePresheafComplex.{w} f).d (n + 1) n) := rfl
  have h2 : (cechFreePresheafComplex.{w} f).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        freeAbelianPresheafFunctor.{w}.map ((Arrow.mk f).cechNerve.δ i) := by
    refine (AlternatingFaceMapComplex.obj_d_eq _ n).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [h1, h2, Functor.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Functor.map_zsmul]; rfl

end SectionsTranslation

/-- The Čech differential on sections: the alternating sum of the restrictions along the
face maps of the Čech nerve. -/
noncomputable def cechPresheafD {D : Type w₂} [Category.{w₁} D] {V U : D} (g : V ⟶ U)
    [∀ k : ℕ, HasWidePullback (Arrow.mk g).right
      (fun _ : Fin (k + 1) ↦ (Arrow.mk g).left) fun _ ↦ (Arrow.mk g).hom]
    (F : Dᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    F.obj (op ((Arrow.mk g).cechNerve.obj (op ⦋n⦌))) ⟶
      F.obj (op ((Arrow.mk g).cechNerve.obj (op ⦋n + 1⦌))) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map ((Arrow.mk g).cechNerve.δ i).op

section SectionsTranslation

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasFiniteWidePullbacks C]

/-- Under `freeAbelianSheafHomEquiv`, precomposition with the Čech differential of free
abelian sheaves corresponds to the Čech differential on sections. -/
lemma freeAbelianSheafHomEquiv_cechFreeD_comp {U V : C} (f : V ⟶ U)
    {F : Sheaf J AddCommGrpCat.{max w v}} (n : ℕ) (ψ : cechFree.{w} J f n ⟶ F) :
    freeAbelianSheafHomEquiv (cechFreeD.{w} J f n ≫ ψ) =
      cechPresheafD f F.obj n (freeAbelianSheafHomEquiv ψ) := by
  rw [cechFreeD_eq, Preadditive.sum_comp]
  have h1 : ∀ i : Fin (n + 2),
      ((-1 : ℤ) ^ (i : ℕ) • (freeAbelianSheafFunctor.{w} J).map ((Arrow.mk f).cechNerve.δ i)) ≫
          ψ =
        (-1 : ℤ) ^ (i : ℕ) •
          ((freeAbelianSheafFunctor.{w} J).map ((Arrow.mk f).cechNerve.δ i) ≫ ψ) :=
    fun i ↦ Preadditive.zsmul_comp _ _ _
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, freeAbelianSheafHomEquiv_sum]
  have h2 : ∀ i : Fin (n + 2),
      freeAbelianSheafHomEquiv ((-1 : ℤ) ^ (i : ℕ) •
          ((freeAbelianSheafFunctor.{w} J).map ((Arrow.mk f).cechNerve.δ i) ≫ ψ)) =
        (-1 : ℤ) ^ (i : ℕ) •
          (F.obj.map ((Arrow.mk f).cechNerve.δ i).op (freeAbelianSheafHomEquiv ψ)) := by
    intro i
    rw [freeAbelianSheafHomEquiv_zsmul, freeAbelianSheafHomEquiv_naturality_left]
    rfl
  rw [Finset.sum_congr rfl fun i _ ↦ h2 i]
  have h3 : cechPresheafD f F.obj n (freeAbelianSheafHomEquiv ψ) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) • F.obj.map ((Arrow.mk f).cechNerve.δ i).op)
        (freeAbelianSheafHomEquiv ψ) := by
    rw [cechPresheafD]
    exact AddCommGrpCat.hom_sum_apply _ _ _
  rw [h3]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (AddCommGrpCat.hom_zsmul_apply _ _ _).symm

/-- A positive-degree Čech cocycle of an injective abelian sheaf on any site is a
coboundary. -/
lemma exists_cechPresheafD_eq {U V : C} (f : V ⟶ U)
    (I : Sheaf J AddCommGrpCat.{max w v}) (hI : Injective I) (m : ℕ)
    (x : I.obj.obj (op ((Arrow.mk f).cechNerve.obj (op ⦋m + 1⦌))))
    (hx : cechPresheafD f I.obj (m + 1) x = 0) :
    ∃ y, cechPresheafD f I.obj m y = x := by
  have := hI
  have hφ : cechFreeD.{w} J f (m + 1) ≫ freeAbelianSheafHomEquiv.{w}.symm x = 0 := by
    apply freeAbelianSheafHomEquiv.{w}.injective
    rw [freeAbelianSheafHomEquiv_cechFreeD_comp, Equiv.apply_symm_apply, hx,
      freeAbelianSheafHomEquiv_zero]
  have hexact := cechFree_exact_succ.{w} J f m
  refine ⟨freeAbelianSheafHomEquiv.{w}
    (hexact.descToInjective (freeAbelianSheafHomEquiv.{w}.symm x) hφ), ?_⟩
  rw [← freeAbelianSheafHomEquiv_cechFreeD_comp]
  have hψ : cechFreeD.{w} J f m ≫
      hexact.descToInjective (freeAbelianSheafHomEquiv.{w}.symm x) hφ =
        freeAbelianSheafHomEquiv.{w}.symm x :=
    hexact.comp_descToInjective (freeAbelianSheafHomEquiv.{w}.symm x) hφ
  rw [hψ, Equiv.apply_symm_apply]

/-- Postcomposing `f : V ⟶ U` with an isomorphism `e : U ≅ U'` induces a canonical
isomorphism of Čech nerves, compatibly with all face maps. -/
noncomputable def cechNerveCompIso {V U U' : C} (f : V ⟶ U) (e : U ≅ U') :
    (Arrow.mk f).cechNerve ≅ (Arrow.mk (f ≫ e.hom)).cechNerve :=
  NatIso.ofComponents (fun n ↦
    { hom := WidePullback.lift (WidePullback.base (fun _ ↦ (Arrow.mk f).hom) ≫ e.hom)
        (fun i ↦ WidePullback.π (fun _ ↦ (Arrow.mk f).hom) i)
        (fun i ↦ by
          change WidePullback.π (fun _ ↦ (Arrow.mk f).hom) i ≫ (f ≫ e.hom) = _
          rw [← Category.assoc]
          exact congrArg (· ≫ e.hom) (WidePullback.π_arrow (fun _ ↦ (Arrow.mk f).hom) i))
      inv := WidePullback.lift (WidePullback.base (fun _ ↦ (Arrow.mk (f ≫ e.hom)).hom) ≫ e.inv)
        (fun i ↦ WidePullback.π (fun _ ↦ (Arrow.mk (f ≫ e.hom)).hom) i)
        (fun i ↦ by
          change WidePullback.π (fun _ ↦ (Arrow.mk (f ≫ e.hom)).hom) i ≫ f =
            WidePullback.base (fun _ ↦ (Arrow.mk (f ≫ e.hom)).hom) ≫ e.inv
          rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
          exact WidePullback.π_arrow (fun _ ↦ (Arrow.mk (f ≫ e.hom)).hom) i)
      hom_inv_id := by
        apply WidePullback.hom_ext
        · intro i; simp
        · simp
      inv_hom_id := by
        apply WidePullback.hom_ext
        · intro i; simp
        · simp })
    (fun {n m} α ↦ by
      apply WidePullback.hom_ext
      · intro i
        simp only [Category.assoc, WidePullback.lift_π]
        rw [cechNerve_map_comp_π, cechNerve_map_comp_π, WidePullback.lift_π]
      · simp only [Category.assoc, WidePullback.lift_base]
        rw [cechNerve_map_comp_base_assoc, cechNerve_map_comp_base, WidePullback.lift_base])

/-- Transporting the exactness of the Čech complex on sections along postcomposition with
an isomorphism `e : U ≅ U'`. -/
lemma exists_cechFreeD_comp_of_iso {V U U' : C} (f : V ⟶ U) (e : U ≅ U')
    {F : Sheaf J AddCommGrpCat.{max w v}} {m : ℕ}
    (h : ∀ φ : cechFree.{w} J f (m + 1) ⟶ F, cechFreeD.{w} J f (m + 1) ≫ φ = 0 →
      ∃ ψ : cechFree.{w} J f m ⟶ F, φ = cechFreeD.{w} J f m ≫ ψ)
    (φ : cechFree.{w} J (f ≫ e.hom) (m + 1) ⟶ F)
    (hφ : cechFreeD.{w} J (f ≫ e.hom) (m + 1) ≫ φ = 0) :
    ∃ ψ : cechFree.{w} J (f ≫ e.hom) m ⟶ F, φ = cechFreeD.{w} J (f ≫ e.hom) m ≫ ψ := by
  let iso : ∀ k, cechFree.{w} J f k ≅ cechFree.{w} J (f ≫ e.hom) k :=
    fun k ↦ (freeAbelianSheafFunctor.{w} J).mapIso ((cechNerveCompIso f e).app (op ⦋k⦌))
  have hcomm : ∀ k, cechFreeD.{w} J f k ≫ (iso k).hom =
      (iso (k + 1)).hom ≫ cechFreeD.{w} J (f ≫ e.hom) k := fun k ↦ by
    simp only [cechFreeD_eq, Preadditive.sum_comp, Preadditive.comp_sum, iso]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    congr 1
    simp only [Functor.mapIso_hom, ← Functor.map_comp]
    congr 1
    exact (cechNerveCompIso f e).hom.naturality (SimplexCategory.δ i).op
  have hφ' : cechFreeD.{w} J f (m + 1) ≫ ((iso (m + 1)).hom ≫ φ) = 0 := by
    rw [← Category.assoc, hcomm (m + 1), Category.assoc, hφ, comp_zero]
  obtain ⟨ψ', hψ'⟩ := h ((iso (m + 1)).hom ≫ φ) hφ'
  refine ⟨(iso m).inv ≫ ψ', ?_⟩
  rw [← cancel_epi (iso (m + 1)).hom, hψ', ← Category.assoc, ← hcomm m, Category.assoc,
    Iso.hom_inv_id_assoc]

end SectionsTranslation

/-! ### Objects carrying Čech nerve data -/

section CechIter

variable {D : Type w₂} [Category.{w₁} D] {V U : D}

variable (g : V ⟶ U) [∀ k : ℕ, HasWidePullback (Arrow.mk g).right
    (fun _ : Fin (k + 1) ↦ (Arrow.mk g).left) fun _ ↦ (Arrow.mk g).hom]

/-- Data exhibiting `P` as the `n`-th object of the Čech nerve of `g`. -/
structure IsCechNerveAt (n : ℕ) (P : D) where
  /-- The projections to `V`. -/
  π : Fin (n + 1) → (P ⟶ V)
  /-- The structure map to `U`. -/
  base : P ⟶ U
  wπ : ∀ j, π j ≫ g = base
  /-- The comparison isomorphism with the wide pullback. -/
  iso : P ≅ (Arrow.mk g).cechNerve.obj (op ⦋n⦌)
  iso_π : ∀ j, iso.hom ≫ WidePullback.π (fun _ : Fin (n + 1) ↦ (Arrow.mk g).hom) j = π j
  iso_base : iso.hom ≫ WidePullback.base (fun _ : Fin (n + 1) ↦ (Arrow.mk g).hom) = base

/-- Forgetting the last projection of a Čech nerve object. -/
noncomputable def cechNerveForgetLast (k : ℕ) :
    (Arrow.mk g).cechNerve.obj (op ⦋k + 1⦌) ⟶ (Arrow.mk g).cechNerve.obj (op ⦋k⦌) :=
  WidePullback.lift (WidePullback.base _)
    (fun j : Fin (k + 1) ↦ WidePullback.π (fun _ : Fin (k + 2) ↦ (Arrow.mk g).hom) j.castSucc)
    (fun _ ↦ WidePullback.π_arrow _ _)

@[reassoc (attr := simp)]
lemma cechNerveForgetLast_π (k : ℕ) (j : Fin (k + 1)) :
    cechNerveForgetLast g k ≫ WidePullback.π (fun _ : Fin (k + 1) ↦ (Arrow.mk g).hom) j =
      WidePullback.π (fun _ : Fin (k + 2) ↦ (Arrow.mk g).hom) j.castSucc :=
  WidePullback.lift_π _ _ _ _ j

@[reassoc (attr := simp)]
lemma cechNerveForgetLast_base (k : ℕ) :
    cechNerveForgetLast g k ≫ WidePullback.base (fun _ : Fin (k + 1) ↦ (Arrow.mk g).hom) =
      WidePullback.base (fun _ : Fin (k + 2) ↦ (Arrow.mk g).hom) :=
  WidePullback.lift_base _ _ _ _

namespace IsCechNerveAt

variable {g} {n : ℕ} {P : D}

@[reassoc]
lemma inv_π (h : IsCechNerveAt g n P) (j : Fin (n + 1)) :
    h.iso.inv ≫ h.π j = WidePullback.π (fun _ : Fin (n + 1) ↦ (Arrow.mk g).hom) j := by
  rw [← h.iso_π, Iso.inv_hom_id_assoc]

@[reassoc]
lemma inv_base (h : IsCechNerveAt g n P) :
    h.iso.inv ≫ h.base = WidePullback.base (fun _ : Fin (n + 1) ↦ (Arrow.mk g).hom) := by
  rw [← h.iso_base, Iso.inv_hom_id_assoc]

lemma hom_ext (h : IsCechNerveAt g n P) {Z : D} {t₁ t₂ : Z ⟶ P}
    (hπ : ∀ j, t₁ ≫ h.π j = t₂ ≫ h.π j) (hbase : t₁ ≫ h.base = t₂ ≫ h.base) :
    t₁ = t₂ := by
  rw [← cancel_mono h.iso.hom]
  apply WidePullback.hom_ext
  · intro j
    rw [Category.assoc, Category.assoc, h.iso_π, hπ]
  · rw [Category.assoc, Category.assoc, h.iso_base, hbase]

variable (g) in
/-- `V` itself is the `0`-th object of the Čech nerve of `g`. -/
noncomputable def zero : IsCechNerveAt g 0 V where
  π _ := 𝟙 V
  base := g
  wπ _ := Category.id_comp g
  iso :=
    { hom := WidePullback.lift g (fun _ : Fin 1 ↦ 𝟙 V) (fun _ ↦ Category.id_comp g)
      inv := WidePullback.π (fun _ : Fin 1 ↦ (Arrow.mk g).hom) 0
      hom_inv_id := WidePullback.lift_π _ _ _ _ 0
      inv_hom_id := by
        apply WidePullback.hom_ext
        · intro j
          rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
          exact congrArg (WidePullback.π fun _ : Fin 1 ↦ (Arrow.mk g).hom)
            (Subsingleton.elim (0 : Fin 1) j)
        · rw [Category.assoc, WidePullback.lift_base, Category.id_comp]
          exact WidePullback.π_arrow _ 0 }
  iso_π j := WidePullback.lift_π _ _ _ _ j
  iso_base := WidePullback.lift_base _ _ _ _

@[simp]
lemma zero_π (j : Fin 1) : (zero g).π j = 𝟙 V := rfl

@[simp]
lemma zero_base : (zero g).base = g := rfl

/-- Extend Čech nerve data one degree up along a binary pullback. The new projections,
base map and the comparison equations are supplied as data to avoid definitional
unfolding issues at use sites. -/
noncomputable def succ (h : IsCechNerveAt g n P) {P' : D} {fst : P' ⟶ P} {snd : P' ⟶ V}
    (sq : IsPullback fst snd h.base g) (π' : Fin (n + 2) → (P' ⟶ V)) (base' : P' ⟶ U)
    (hπ : ∀ j : Fin (n + 1), π' j.castSucc = fst ≫ h.π j)
    (hlast : π' (Fin.last (n + 1)) = snd) (hbase : base' = snd ≫ g) :
    IsCechNerveAt g (n + 1) P' := by
  have wπ' : ∀ j : Fin (n + 2), π' j ≫ g = base' := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hlast, hbase]
    | cast j => rw [hπ, hbase, Category.assoc, h.wπ, sq.w]
  have hcomm : (cechNerveForgetLast g n ≫ h.iso.inv) ≫ h.base =
      WidePullback.π (fun _ : Fin (n + 2) ↦ (Arrow.mk g).hom) (Fin.last (n + 1)) ≫ g := by
    rw [Category.assoc, h.inv_base, cechNerveForgetLast_base]
    exact (WidePullback.π_arrow _ _).symm
  have hfst : WidePullback.lift (arrows := fun _ : Fin (n + 2) ↦ (Arrow.mk g).hom)
      base' π' wπ' ≫ cechNerveForgetLast g n = fst ≫ h.iso.hom := by
    apply WidePullback.hom_ext
    · intro j
      rw [Category.assoc, Category.assoc, cechNerveForgetLast_π, WidePullback.lift_π,
        h.iso_π, hπ]
    · rw [Category.assoc, Category.assoc, cechNerveForgetLast_base, WidePullback.lift_base,
        h.iso_base, hbase, sq.w]
  refine
    { π := π'
      base := base'
      wπ := wπ'
      iso :=
        { hom := WidePullback.lift (arrows := fun _ : Fin (n + 2) ↦ (Arrow.mk g).hom)
            base' π' wπ'
          inv := sq.lift (cechNerveForgetLast g n ≫ h.iso.inv)
            (WidePullback.π (fun _ : Fin (n + 2) ↦ (Arrow.mk g).hom) (Fin.last (n + 1)))
            hcomm
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      iso_π := fun j ↦ WidePullback.lift_π _ _ _ _ j
      iso_base := WidePullback.lift_base _ _ _ _ }
  · apply sq.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, hfst, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, IsPullback.lift_snd, WidePullback.lift_π, hlast, Category.id_comp]
  · apply WidePullback.hom_ext
    · intro j
      rw [Category.assoc, Category.id_comp]
      induction j using Fin.lastCases with
      | last => rw [WidePullback.lift_π, hlast, IsPullback.lift_snd]
      | cast j =>
        rw [WidePullback.lift_π, hπ, ← Category.assoc, IsPullback.lift_fst,
          Category.assoc, h.inv_π, cechNerveForgetLast_π]
    · rw [Category.assoc, Category.id_comp, WidePullback.lift_base, hbase,
        ← Category.assoc, IsPullback.lift_snd]
      exact WidePullback.π_arrow _ _

@[simp]
lemma succ_π (h : IsCechNerveAt g n P) {P' : D} {fst : P' ⟶ P} {snd : P' ⟶ V}
    (sq : IsPullback fst snd h.base g) (π' : Fin (n + 2) → (P' ⟶ V)) (base' : P' ⟶ U)
    (hπ : ∀ j : Fin (n + 1), π' j.castSucc = fst ≫ h.π j)
    (hlast : π' (Fin.last (n + 1)) = snd) (hbase : base' = snd ≫ g) (j : Fin (n + 2)) :
    (h.succ sq π' base' hπ hlast hbase).π j = π' j := rfl

@[simp]
lemma succ_base (h : IsCechNerveAt g n P) {P' : D} {fst : P' ⟶ P} {snd : P' ⟶ V}
    (sq : IsPullback fst snd h.base g) (π' : Fin (n + 2) → (P' ⟶ V)) (base' : P' ⟶ U)
    (hπ : ∀ j : Fin (n + 1), π' j.castSucc = fst ≫ h.π j)
    (hlast : π' (Fin.last (n + 1)) = snd) (hbase : base' = snd ≫ g) :
    (h.succ sq π' base' hπ hlast hbase).base = base' := rfl

/-- The `i`-th face map between objects carrying Čech nerve data. -/
noncomputable def face {P' P : D} (h' : IsCechNerveAt g (n + 1) P') (h : IsCechNerveAt g n P)
    (i : Fin (n + 2)) : P' ⟶ P :=
  h'.iso.hom ≫ (Arrow.mk g).cechNerve.δ i ≫ h.iso.inv

@[reassoc]
lemma face_π {P' P : D} (h' : IsCechNerveAt g (n + 1) P') (h : IsCechNerveAt g n P)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    h'.face h i ≫ h.π j = h'.π ((SimplexCategory.δ i).toOrderHom j) := by
  have hδ : (Arrow.mk g).cechNerve.δ i ≫
      WidePullback.π (fun _ : Fin (n + 1) ↦ (Arrow.mk g).hom) j =
        WidePullback.π (fun _ : Fin (n + 2) ↦ (Arrow.mk g).hom)
          ((SimplexCategory.δ i).toOrderHom j) :=
    cechNerve_map_comp_π g ((SimplexCategory.δ i).op) j
  rw [face, Category.assoc, Category.assoc, h.inv_π, hδ, h'.iso_π]

@[reassoc]
lemma face_base {P' P : D} (h' : IsCechNerveAt g (n + 1) P') (h : IsCechNerveAt g n P)
    (i : Fin (n + 2)) :
    h'.face h i ≫ h.base = h'.base := by
  have hδ : (Arrow.mk g).cechNerve.δ i ≫
      WidePullback.base (fun _ : Fin (n + 1) ↦ (Arrow.mk g).hom) =
        WidePullback.base (fun _ : Fin (n + 2) ↦ (Arrow.mk g).hom) :=
    cechNerve_map_comp_base g ((SimplexCategory.δ i).op)
  rw [face, Category.assoc, Category.assoc, h.inv_base, hδ, h'.iso_base]

/-- A morphism satisfying the simplicial identities of the `i`-th face map is the `i`-th
face map. -/
lemma eq_face {P' P : D} (h' : IsCechNerveAt g (n + 1) P') (h : IsCechNerveAt g n P)
    (i : Fin (n + 2)) {t : P' ⟶ P}
    (htπ : ∀ j, t ≫ h.π j = h'.π ((SimplexCategory.δ i).toOrderHom j))
    (htbase : t ≫ h.base = h'.base) :
    t = h'.face h i :=
  h.hom_ext (fun j ↦ by rw [htπ, face_π]) (by rw [htbase, face_base])

/-- The alternating sum of the face maps, on sections of an abelian presheaf. -/
noncomputable def faceD {P' P : D} (h' : IsCechNerveAt g (n + 1) P')
    (h : IsCechNerveAt g n P) (F : Dᵒᵖ ⥤ AddCommGrpCat.{w}) :
    F.obj (op P) ⟶ F.obj (op P') :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map ((h'.face h i).op)

/-- The alternating sum of the face maps is conjugate to the Čech differential on
sections. -/
lemma faceD_eq {P' P : D} (h' : IsCechNerveAt g (n + 1) P') (h : IsCechNerveAt g n P)
    (F : Dᵒᵖ ⥤ AddCommGrpCat.{w}) :
    h'.faceD h F =
      F.map (h.iso.inv.op) ≫ cechPresheafD g F n ≫ F.map (h'.iso.hom.op) := by
  rw [faceD, cechPresheafD, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  congr 1
  rw [face, op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]

end IsCechNerveAt

/-- Restriction along an isomorphism followed by restriction along its inverse is the
identity, elementwise. -/
lemma map_op_hom_inv_apply {F : Dᵒᵖ ⥤ AddCommGrpCat.{w}} {X Y : D} (e : X ≅ Y)
    (t : F.obj (op Y)) :
    F.map (e.inv.op) (F.map (e.hom.op) t) = t := by
  have h : F.map (e.hom.op) ≫ F.map (e.inv.op) = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id, Functor.map_id]
  have := ConcreteCategory.congr_hom h t
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this

/-- Restriction along the inverse of an isomorphism followed by restriction along the
isomorphism is the identity, elementwise. -/
lemma map_op_inv_hom_apply {F : Dᵒᵖ ⥤ AddCommGrpCat.{w}} {X Y : D} (e : X ≅ Y)
    (t : F.obj (op X)) :
    F.map (e.hom.op) (F.map (e.inv.op) t) = t := by
  have h : F.map (e.inv.op) ≫ F.map (e.hom.op) = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id, Functor.map_id]
  have := ConcreteCategory.congr_hom h t
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this

end CechIter

end CategoryTheory
