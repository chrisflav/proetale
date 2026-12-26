/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Algebra.HenselianRingHom

/-!
# Generalized `P`-Henselization along a ring homomorphism

Given a morphism property `P` of `CommRingCat` and an `R`-algebra `A`, we define the
**generalized `P`-Henselization** `HenselizationAlong P R A` as the pointwise left Kan extension /
density comonad object `MorphismProperty.henselizationObj P (CommRingCat.ofHom (algebraMap R A))`
from `Proetale.Mathlib.CategoryTheory.MorphismProperty.Henselization`.

It inherits `Ind-P` (`ind_mem`, `indEtale`, `indZariski`), `P`-Henselianity of `toBase`
(`isHenselianAlong_toBase`, `isHenselian_toBase`, `isZariskian_toBase`), the universal property
(`existsUnique_lift`, `lift`, `liftEquiv`), the characterization
`isHenselianAlong_iff_bijective_algebraMap`, functoriality (`mapRingHom`), and invariance under
`Ind-P` base change (`bijective_map_of_ind`) directly from the general categorical API.
-/

universe u

open CategoryTheory Limits

noncomputable section

/-! ## Section 2: Construction and universal property of `HenselizationAlong P R A` -/

namespace HenselizationAlong

section Definition

variable (P : MorphismProperty CommRingCat.{u})
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The **generalized `P`-Henselization** of `R` along `R → A`, defined directly as the
pointwise left Kan extension (density comonad) object
`MorphismProperty.henselizationObj P (CommRingCat.ofHom (algebraMap R A))` in `CommRingCat`. -/
def _root_.HenselizationAlong (P : MorphismProperty CommRingCat.{u})
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [(MorphismProperty.Under.forget P ⊤ (CommRingCat.of R)).HasLeftKanExtension
      (MorphismProperty.Under.forget P ⊤ (CommRingCat.of R))] : Type u :=
  (MorphismProperty.henselizationObj P (CommRingCat.ofHom (algebraMap R A))).carrier

section Basic

variable [(MorphismProperty.Under.forget P ⊤ (CommRingCat.of R)).HasLeftKanExtension
  (MorphismProperty.Under.forget P ⊤ (CommRingCat.of R))]

instance : CommRing (HenselizationAlong P R A) :=
  (MorphismProperty.henselizationObj P (CommRingCat.ofHom (algebraMap R A))).commRing

instance : Algebra R (HenselizationAlong P R A) :=
  (MorphismProperty.henselizationLeft P (CommRingCat.ofHom (algebraMap R A))).hom.toAlgebra

/-- The canonical `R`-algebra map `toBase : HenselizationAlong P R A →ₐ[R] A`, given by the
counit of the density comonad (`MorphismProperty.henselizationRight`). -/
def toBase : HenselizationAlong P R A →ₐ[R] A where
  toRingHom :=
    (MorphismProperty.henselizationRight P (CommRingCat.ofHom (algebraMap R A))).hom
  commutes' r := by
    have h := congrArg CommRingCat.Hom.hom
      (MorphismProperty.henselizationLeft_comp_right P (CommRingCat.ofHom (algebraMap R A)))
    exact RingHom.congr_fun h r

end Basic

section Universal

variable [P.IsMultiplicative] [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
variable [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of R))]

/-- `HenselizationAlong P R A` is `Ind-P` over `R`
(from `MorphismProperty.ind_henselizationLeft`). -/
theorem ind_mem :
    MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R (HenselizationAlong P R A))) :=
  MorphismProperty.ind_henselizationLeft.{u} P (CommRingCat.ofHom (algebraMap R A))

/-- When `P = CommRingCat.etale`, `HenselizationAlong` is ind-étale over `R`. -/
instance indEtale : Algebra.IndEtale R (HenselizationAlong CommRingCat.etale.{u} R A) := by
  rw [← RingHom.IndEtale.algebraMap_iff, RingHom.IndEtale.iff_ind_etale]
  exact ind_mem CommRingCat.etale.{u} R A

/-- When `P = CommRingCat.isLocalIso`, `HenselizationAlong` is ind-Zariski over `R`. -/
instance indZariski :
    Algebra.IndZariski R (HenselizationAlong CommRingCat.isLocalIso.{u} R A) := by
  rw [← RingHom.IndZariski.algebraMap_iff, RingHom.IndZariski.iff_ind_isLocalIso]
  exact ind_mem CommRingCat.isLocalIso.{u} R A

/-- **Universal property of `HenselizationAlong P R A`** (ring-homomorphism form, deduced from
`MorphismProperty.existsUnique_lift_over`). -/
theorem existsUnique_lift {S : Type u} [CommRing S] (φ : R →+* S) (g : S →+* A)
    (hg : g.IsHenselianAlong P) (hsq : g.comp φ = algebraMap R A) :
    ∃! ψ : HenselizationAlong P R A →+* S,
      ψ.comp (algebraMap R (HenselizationAlong P R A)) = φ ∧
      g.comp ψ = (toBase P R A).toRingHom := by
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψ_uniq⟩ := MorphismProperty.existsUnique_lift_over.{u} P
    (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom φ) (CommRingCat.ofHom g) hg
    (CommRingCat.hom_ext hsq)
  exact ⟨ψ.hom, ⟨congrArg CommRingCat.Hom.hom hψ1, congrArg CommRingCat.Hom.hom hψ2⟩,
    fun ψ' ⟨h1, h2⟩ ↦ congrArg CommRingCat.Hom.hom <|
      hψ_uniq (CommRingCat.ofHom ψ') ⟨CommRingCat.hom_ext h1, CommRingCat.hom_ext h2⟩⟩

/-- **Universal property of `HenselizationAlong P R A`** (`AlgHom` form):
given an `R`-algebra `S` and an `R`-algebra map `g : S →ₐ[R] A` that is `P`-Henselian,
there is a canonical `R`-algebra homomorphism `HenselizationAlong P R A →ₐ[R] S` over `A`. -/
def lift {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) :
    HenselizationAlong P R A →ₐ[R] S where
  toRingHom := (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose
  commutes' r := RingHom.congr_fun
    (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose_spec.1.1 r

@[simp]
lemma comp_lift {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) :
    g.comp (lift P R A g hg) = toBase P R A :=
  AlgHom.toRingHom_injective
    (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose_spec.1.2

@[simp]
lemma lift_apply {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) (x : HenselizationAlong P R A) :
    g (lift P R A g hg x) = toBase P R A x :=
  AlgHom.congr_fun (comp_lift P R A g hg) x

/-- Uniqueness part of the universal property of `HenselizationAlong P R A`. -/
theorem lift_unique {S : Type u} [CommRing S] [Algebra R S] (g : S →ₐ[R] A)
    (hg : g.toRingHom.IsHenselianAlong P) (ψ : HenselizationAlong P R A →ₐ[R] S)
    (hψ : g.comp ψ = toBase P R A) :
    ψ = lift P R A g hg := by
  apply AlgHom.toRingHom_injective
  exact (existsUnique_lift P R A (algebraMap R S) g.toRingHom hg g.comp_algebraMap).choose_spec.2
    ψ.toRingHom ⟨ψ.comp_algebraMap, congrArg AlgHom.toRingHom hψ⟩

/-- **Adjunction / universal bijection in the slice category over `A`**:
for any `P`-Henselian ring homomorphism `g : S →+* A`, precomposition with
`algebraMap R (H_P(R → A))` induces a bijection between ring homomorphisms
`H_P(R → A) →+* S` over `A` and ring homomorphisms `R →+* S` over `A`. -/
def liftEquiv {S : Type u} [CommRing S] (g : S →+* A) (hg : g.IsHenselianAlong P) :
    { ψ : HenselizationAlong P R A →+* S // g.comp ψ = (toBase P R A).toRingHom } ≃
      { φ : R →+* S // g.comp φ = algebraMap R A } where
  toFun ψ :=
    ⟨ψ.val.comp (algebraMap R (HenselizationAlong P R A)), by
      rw [← RingHom.comp_assoc, ψ.property]
      exact (toBase P R A).comp_algebraMap⟩
  invFun φ :=
    ⟨(existsUnique_lift P R A φ.val g hg φ.property).choose,
      (existsUnique_lift P R A φ.val g hg φ.property).choose_spec.1.2⟩
  left_inv ψ := by
    apply Subtype.ext
    exact ((existsUnique_lift P R A (ψ.val.comp (algebraMap R _)) g hg (by
      rw [← RingHom.comp_assoc, ψ.property]; exact (toBase P R A).comp_algebraMap)).choose_spec.2
      ψ.val ⟨rfl, ψ.property⟩).symm
  right_inv φ := by
    apply Subtype.ext
    exact (existsUnique_lift P R A φ.val g hg φ.property).choose_spec.1.1

end Universal

section PreIndSpreads

variable [P.IsMultiplicative] [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
variable [MorphismProperty.PreIndSpreads.{u} P]
variable [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of R))]

/-- **The `P`-Henselization is `P`-Henselian**: the canonical homomorphism
`toBase : HenselizationAlong P R A →+* A` satisfies `RingHom.IsHenselianAlong P`
(from `MorphismProperty.rlp_henselizationRight`). -/
theorem isHenselianAlong_toBase :
    (toBase P R A).toRingHom.IsHenselianAlong P :=
  MorphismProperty.rlp_henselizationRight.{u} P (CommRingCat.ofHom (algebraMap R A))

/-- The étale Henselization along `R → A` is Henselian. -/
theorem isHenselian_toBase :
    (toBase CommRingCat.etale.{u} R A).toRingHom.IsHenselian :=
  isHenselianAlong_toBase CommRingCat.etale.{u} R A

/-- The Zariskization along `R → A` is Zariskian. -/
theorem isZariskian_toBase :
    (toBase CommRingCat.isLocalIso.{u} R A).toRingHom.IsZariskian :=
  isHenselianAlong_toBase CommRingCat.isLocalIso.{u} R A

/-- **Characterization of `P`-Henselian ring homomorphisms**: `algebraMap R A` is `P`-Henselian
if and only if `algebraMap R (HenselizationAlong P R A)` is bijective
(from `MorphismProperty.rlp_iff_isIso_henselizationLeft`). -/
theorem isHenselianAlong_iff_bijective_algebraMap :
    (algebraMap R A).IsHenselianAlong P ↔
      Function.Bijective (algebraMap R (HenselizationAlong P R A)) := by
  change P.rlp (CommRingCat.ofHom (algebraMap R A)) ↔ _
  rw [MorphismProperty.rlp_iff_isIso_henselizationLeft.{u}, ConcreteCategory.isIso_iff_bijective]
  rfl

/-- **Universal bijection for `Ind-P`-algebras over `R`**: postcomposition with `toBase` is a
bijection `(D →ₐ[R] H_P(R → A)) ≃ (D →ₐ[R] A)`. -/
def algHomEquiv_of_ind {D : Type u} [CommRing D] [Algebra R D]
    (hD : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R D))) :
    (D →ₐ[R] HenselizationAlong P R A) ≃ (D →ₐ[R] A) where
  toFun s := (toBase P R A).comp s
  invFun h :=
    { toRingHom := ((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
        (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A)) h.toRingHom
        (by ext r; simp)).choose
      commutes' := fun r ↦ RingHom.congr_fun
        ((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
          (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A)) h.toRingHom
          (by ext r; simp)).choose_spec.1.1 r }
  left_inv s := by
    apply AlgHom.toRingHom_injective
    exact (((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
      (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A))
      ((toBase P R A).comp s).toRingHom
      (by ext r; simp)).choose_spec.2
      s.toRingHom ⟨s.comp_algebraMap, rfl⟩).symm
  right_inv h := by
    apply AlgHom.toRingHom_injective
    exact ((isHenselianAlong_toBase P R A).existsUnique_lift_of_ind
      (algebraMap R D) hD (algebraMap R (HenselizationAlong P R A)) h.toRingHom
      (by ext r; simp)).choose_spec.1.2

/-- **Universal bijection for `P`-algebras over `R`**: postcomposition with `toBase` is a
bijection `(B →ₐ[R] H_P(R → A)) ≃ (B →ₐ[R] A)`. -/
def algHomEquiv_of_mem {B : Type u} [CommRing B] [Algebra R B]
    (hB : P (CommRingCat.ofHom (algebraMap R B))) :
    (B →ₐ[R] HenselizationAlong P R A) ≃ (B →ₐ[R] A) :=
  algHomEquiv_of_ind P R A (MorphismProperty.le_ind.{u} P _ hB)

/-- **Universal bijection for `Ind-P`-algebras over `H_P(R → A)`**: postcomposition with `toBase`
is a bijection `(D →ₐ[H] H) ≃ (D →ₐ[H] A)`. -/
def algHomEquiv_of_ind_over {D : Type u} [CommRing D]
    [Algebra (HenselizationAlong P R A) D]
    (hD : MorphismProperty.ind.{u} P
      (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) D))) :
    letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
    (D →ₐ[HenselizationAlong P R A] HenselizationAlong P R A) ≃
      (D →ₐ[HenselizationAlong P R A] A) :=
  letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
  { toFun := fun s ↦
      { toRingHom := (toBase P R A).toRingHom.comp s.toRingHom
        commutes' := fun h ↦ by
          change toBase P R A (s (algebraMap _ D h)) = toBase P R A h
          rw [s.commutes]; rfl }
    invFun := fun h ↦
      { toRingHom := ((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
          (algebraMap _ D) hD h.toRingHom h.comp_algebraMap).choose
        commutes' := fun x ↦ RingHom.congr_fun
          ((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
            (algebraMap _ D) hD h.toRingHom h.comp_algebraMap).choose_spec.1.1 x }
    left_inv := fun s ↦ by
      apply AlgHom.toRingHom_injective
      exact (((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
        (algebraMap _ D) hD ((toBase P R A).toRingHom.comp s.toRingHom)
        (by ext x; simp)).choose_spec.2
        s.toRingHom ⟨s.comp_algebraMap, rfl⟩).symm
    right_inv := fun h ↦ by
      apply AlgHom.toRingHom_injective
      exact ((isHenselianAlong_toBase P R A).existsUnique_retraction_of_ind
        (algebraMap _ D) hD h.toRingHom h.comp_algebraMap).choose_spec.1.2 }

/-- **Universal bijection for `P`-algebras over `H_P(R → A)`**. -/
def algHomEquiv_of_mem_over {C : Type u} [CommRing C]
    [Algebra (HenselizationAlong P R A) C]
    (hC : P (CommRingCat.ofHom (algebraMap (HenselizationAlong P R A) C))) :
    letI : Algebra (HenselizationAlong P R A) A := (toBase P R A).toRingHom.toAlgebra
    (C →ₐ[HenselizationAlong P R A] HenselizationAlong P R A) ≃
      (C →ₐ[HenselizationAlong P R A] A) :=
  algHomEquiv_of_ind_over P R A (MorphismProperty.le_ind.{u} P _ hC)

/-- **Functoriality**: given a tower `R → S → A`, the categorical functoriality
`MorphismProperty.henselizationMap` induces a canonical ring homomorphism
`H_P(R → A) →+* H_P(S → A)` over `A`. -/
def mapRingHom (S : Type u) [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
    [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of S))] :
    HenselizationAlong P R A →+* HenselizationAlong P S A :=
  (MorphismProperty.henselizationMap.{u} P
    (Arrow.homMk (f := Arrow.mk (CommRingCat.ofHom (algebraMap R A)))
      (g := Arrow.mk (CommRingCat.ofHom (algebraMap S A)))
      (CommRingCat.ofHom (algebraMap R S)) (𝟙 (CommRingCat.of A))
      (by ext r; exact (IsScalarTower.algebraMap_apply R S A r).symm))).hom

@[simp]
lemma toBase_comp_mapRingHom (S : Type u) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of S))] :
    (toBase P S A).toRingHom.comp (mapRingHom P R A S) = (toBase P R A).toRingHom := by
  have h := MorphismProperty.henselizationMap_comp_right.{u} P
    (Arrow.homMk (f := Arrow.mk (CommRingCat.ofHom (algebraMap R A)))
      (g := Arrow.mk (CommRingCat.ofHom (algebraMap S A)))
      (CommRingCat.ofHom (algebraMap R S)) (𝟙 (CommRingCat.of A))
      (by ext r; exact (IsScalarTower.algebraMap_apply R S A r).symm))
  change _ = (MorphismProperty.henselizationRight P (CommRingCat.ofHom (algebraMap R A))).hom
  simp only [Arrow.homMk_right, Category.comp_id] at h
  exact congrArg CommRingCat.Hom.hom h

@[simp]
lemma toBase_map (S : Type u) [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
    [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of S))] (x : HenselizationAlong P R A) :
    toBase P S A (mapRingHom P R A S x) = toBase P R A x :=
  RingHom.congr_fun (toBase_comp_mapRingHom P R A S) x

@[simp]
lemma mapRingHom_algebraMap (S : Type u) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of S))] (r : R) :
    mapRingHom P R A S (algebraMap R (HenselizationAlong P R A) r) =
      algebraMap S (HenselizationAlong P S A) (algebraMap R S r) := by
  have h := MorphismProperty.henselizationLeft_comp_map.{u} P
    (Arrow.homMk (f := Arrow.mk (CommRingCat.ofHom (algebraMap R A)))
      (g := Arrow.mk (CommRingCat.ofHom (algebraMap S A)))
      (CommRingCat.ofHom (algebraMap R S)) (𝟙 (CommRingCat.of A))
      (by ext x; exact (IsScalarTower.algebraMap_apply R S A x).symm))
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) r

/-- **Invariance under `Ind-P` base change**: if `R → S` is `Ind-P` and `R → S → A` commutes,
then `H_P(R → A) → H_P(S → A)` is bijective
(from `MorphismProperty.isIso_henselizationMap_of_ind`). -/
theorem bijective_map_of_ind (S : Type u) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [EssentiallySmall.{u} (P.Under ⊤ (CommRingCat.of S))]
    (hS : MorphismProperty.ind.{u} P (CommRingCat.ofHom (algebraMap R S))) :
    Function.Bijective (mapRingHom P R A S) := by
  let φ : Arrow.mk (CommRingCat.ofHom (algebraMap R A)) ⟶
      Arrow.mk (CommRingCat.ofHom (algebraMap S A)) :=
    Arrow.homMk (CommRingCat.ofHom (algebraMap R S)) (𝟙 (CommRingCat.of A))
      (by ext r; exact (IsScalarTower.algebraMap_apply R S A r).symm)
  have : IsIso φ.right := inferInstanceAs (IsIso (𝟙 (CommRingCat.of A)))
  have : IsIso (MorphismProperty.henselizationMap.{u} P φ) :=
    MorphismProperty.isIso_henselizationMap_of_ind.{u} P φ hS
  exact (ConcreteCategory.isIso_iff_bijective (MorphismProperty.henselizationMap.{u} P φ)).mp
    inferInstance

end PreIndSpreads

end Definition

end HenselizationAlong


end
