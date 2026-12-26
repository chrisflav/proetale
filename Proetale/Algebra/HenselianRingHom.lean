/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Proetale.Algebra.Etale
import Proetale.Algebra.IndEtale
import Proetale.Algebra.IndZariski
import Proetale.Mathlib.CategoryTheory.MorphismProperty.Henselization
import Proetale.Mathlib.RingTheory.Henselian

/-!
# `P`-Henselian ring homomorphisms

Given a morphism property `P` of `CommRingCat` (in particular `P = CommRingCat.etale` or
`P = CommRingCat.isLocalIso`), we instantiate `P.rlp` from
`Proetale.Mathlib.CategoryTheory.MorphismProperty.Henselization` on `CommRingCat` to define
**`P`-Henselian ring homomorphisms** (`RingHom.IsHenselianAlong P f`), specializing to
**Henselian** (`RingHom.IsHenselian`) and **Zariskian** (`RingHom.IsZariskian`) ring
homomorphisms.

## Main results

- Equivalent to existence of retractions for `P`-maps over `f` (`iff_exists_retraction`),
  unique right lifting against `P` and `Ind-P` (`existsUnique_lift_of_mem`,
  `existsUnique_lift_of_ind`), closure under composition (`comp`), and right cancellation
  (`of_comp`).
- `RingHom.IsZariskian.ker_le_jacobson` and `RingHom.IsZariskian.existsUnique_idempotent_lift`.
- `RingHom.IsHenselian.henselianRing_ker` and
  `RingHom.IsHenselian.existsUnique_monic_mul_of_map_eq_mul`.
- Special cases: `IsLocalRing.isZariskian_residue`, `HenselianLocalRing.iff_isHenselian_residue`,
  `Field.isHenselian_of_isSepClosed`, and `HenselianRing.exists_retraction_of_standardEtale`.
-/

universe u

open CategoryTheory Limits PrimeSpectrum TensorProduct

noncomputable section

/-! ## Morphism property instances for `CommRingCat.etale` and `CommRingCat.isLocalIso` -/

namespace CommRingCat

/-- The morphism property of local isomorphisms in `CommRingCat`. -/
abbrev isLocalIso : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.IsLocalIso

lemma isLocalIso_le_etale : isLocalIso.{u} ≤ etale.{u} := by
  intro X Y f hf
  change f.hom.Etale
  algebraize [f.hom]
  have : Algebra.IsLocalIso X Y := hf
  have : Algebra.Etale X Y := Algebra.IsLocalIso.etale X Y
  rwa [← f.hom.algebraMap_toAlgebra, RingHom.etale_algebraMap]

instance : isLocalIso.{u}.IsMultiplicative where
  id_mem R := by
    change (RingHom.id R).IsLocalIso
    exact RingHom.IsLocalIso.of_bijective Function.bijective_id
  comp_mem {_ _ _} _ _ hf hg := RingHom.IsLocalIso.comp hg hf

instance (R : CommRingCat.{u}) :
    EssentiallySmall.{u} (MorphismProperty.Under isLocalIso.{u} ⊤ R) :=
  essentiallySmall_of_le (fun _ _ _ hf ↦
    .of_finitePresentation (isLocalIso_le_etale _ hf).finitePresentation) _

/-- Any surjective étale ring homomorphism is a localization away from an idempotent, hence a
local isomorphism. -/
lemma isLocalIso_of_etale_of_surjective {X Y : CommRingCat.{u}} (f : X ⟶ Y)
    (hf : etale f) (hsurj : Function.Surjective f.hom) :
    isLocalIso f := by
  change f.hom.IsLocalIso
  algebraize [f.hom]
  have : Algebra.Etale X Y := hf
  have hsurj' : Function.Surjective (Algebra.ofId X Y) := hsurj
  obtain ⟨e, he, hfe⟩ :=
    (Ideal.isIdempotentElem_iff_of_fg _
      (Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId X Y) hsurj')).mp
      ((Algebra.FormallyEtale.iff_of_surjective hsurj').mp inferInstance)
  have : IsLocalization.Away (1 - e) Y :=
    IsLocalization.away_of_isIdempotentElem he.one_sub (hfe.trans (by simp)) hsurj'
  have : Algebra.IsStandardOpenImmersion X Y := ⟨1 - e, inferInstance⟩
  have : Algebra.IsLocalIso X Y := inferInstance
  rwa [← f.hom.algebraMap_toAlgebra, RingHom.isLocalIso_algebraMap]

instance : etale.{u}.HasOfPrecompProperty etale.{u} where
  of_precomp {X Y Z} f g hf hfg := by
    change g.hom.Etale
    algebraize [f.hom, g.hom, (f ≫ g).hom]
    have : Algebra.Etale X Y := hf
    have : Algebra.Etale X Z := hfg
    have : IsScalarTower X Y Z := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.Etale Y Z := Algebra.Etale.of_restrictScalars X Y Z
    rwa [← g.hom.algebraMap_toAlgebra, RingHom.etale_algebraMap]

/-- For any étale morphism `f : X ⟶ Y`, the codiagonal `pushout f f ⟶ Y` is étale. -/
lemma etale_codiag {X Y : CommRingCat.{u}} (f : X ⟶ Y) (hf : etale f) :
    etale (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y) :=
  MorphismProperty.codiag_mem f hf

/-- For any local isomorphism `f : X ⟶ Y`, the codiagonal `pushout f f ⟶ Y` is a local
isomorphism. -/
lemma isLocalIso_codiag {X Y : CommRingCat.{u}} (f : X ⟶ Y) (hf : isLocalIso f) :
    isLocalIso (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y) := by
  refine isLocalIso_of_etale_of_surjective _ (etale_codiag f (isLocalIso_le_etale f hf)) ?_
  intro y
  refine ⟨(pushout.inl f f).hom y, ?_⟩
  have h := congrArg (fun k : Y ⟶ Y ↦ k.hom y)
    (pushout.inl_desc (𝟙 Y) (𝟙 Y) (rfl : f ≫ 𝟙 Y = f ≫ 𝟙 Y))
  exact h

instance : isLocalIso.{u}.HasOfPrecompProperty isLocalIso.{u} :=
  MorphismProperty.hasOfPrecompProperty_of_codiag fun f _ hf ↦ isLocalIso_codiag f hf

end CommRingCat

/-! ## Section 1: `P`-Henselian ring homomorphisms -/

/-- A ring homomorphism `f : R →+* A` is **`P`-Henselian** if `CommRingCat.ofHom f` has the right
lifting property against `P` (`P.rlp (CommRingCat.ofHom f)`).
Under the standard closure properties on `P`, this is equivalent to existence of retractions for
`P`-maps over `f`, unique right lifting against `P` and `Ind-P`, and bijectivity of
`R → H_P(R → A)`. -/
def RingHom.IsHenselianAlong (P : MorphismProperty CommRingCat.{u})
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) : Prop :=
  P.rlp (CommRingCat.ofHom f)

/-- A ring homomorphism `f : R →+* A` is **Henselian** if it is `etale`-Henselian
(has the right lifting property against étale ring homomorphisms). -/
abbrev RingHom.IsHenselian {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) : Prop :=
  f.IsHenselianAlong CommRingCat.etale.{u}

/-- A ring homomorphism `f : R →+* A` is **Zariskian** if it is `isLocalIso`-Henselian
(has the right lifting property against local isomorphisms). -/
abbrev RingHom.IsZariskian {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) : Prop :=
  f.IsHenselianAlong CommRingCat.isLocalIso.{u}

namespace RingHom.IsHenselianAlong

variable {P P₁ P₂ : MorphismProperty CommRingCat.{u}}

/-- Antitonicity in the morphism property `P`: if `P₁ ≤ P₂` and `f` is `P₂`-Henselian, then
`f` is `P₁`-Henselian. -/
lemma mono (hP : P₁ ≤ P₂) {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.IsHenselianAlong P₂) : f.IsHenselianAlong P₁ :=
  fun _ _ u hu ↦ hf u (hP _ hu)

/-- Every Henselian ring homomorphism is Zariskian. -/
lemma _root_.RingHom.IsHenselian.isZariskian {R A : Type u} [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselian) : f.IsZariskian :=
  hf.mono CommRingCat.isLocalIso_le_etale

/-- Every bijective ring homomorphism is `P`-Henselian for any `P`. -/
lemma of_bijective {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : Function.Bijective f) : f.IsHenselianAlong P := by
  have : IsIso (CommRingCat.ofHom f) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom f)).mpr hf
  exact MorphismProperty.rlp_of_isIso P (CommRingCat.ofHom f)

/-- The identity ring homomorphism is `P`-Henselian for any `P`. -/
lemma id (R : Type u) [CommRing R] : (RingHom.id R).IsHenselianAlong P :=
  of_bijective Function.bijective_id

/-- **Composition**: the composite of two `P`-Henselian ring homomorphisms is `P`-Henselian. -/
theorem comp {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    {f : R →+* S} {g : S →+* A} (hg : g.IsHenselianAlong P) (hf : f.IsHenselianAlong P) :
    (g.comp f).IsHenselianAlong P :=
  P.rlp.comp_mem (CommRingCat.ofHom f) (CommRingCat.ofHom g) hf hg

/-- Precomposing a `P`-Henselian ring homomorphism with a ring isomorphism preserves
`P`-Henselianity. -/
lemma of_comp_ringEquiv {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A]
    (e : R ≃+* R') {f : R' →+* A} (hf : f.IsHenselianAlong P) :
    (f.comp e.toRingHom).IsHenselianAlong P :=
  hf.comp (of_bijective e.bijective)

/-- Postcomposing a `P`-Henselian ring homomorphism with a ring isomorphism preserves
`P`-Henselianity. -/
lemma of_ringEquiv_comp {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A']
    (e : A ≃+* A') {f : R →+* A} (hf : f.IsHenselianAlong P) :
    (e.toRingHom.comp f).IsHenselianAlong P :=
  (of_bijective e.bijective).comp hf

/-- Characterization of `P`-Henselianity via existence of retractions for `P`-maps over `f`,
deduced from `MorphismProperty.rlp_iff_exists_retraction`. -/
theorem iff_exists_retraction [P.IsStableUnderCobaseChange]
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} :
    f.IsHenselianAlong P ↔
      ∀ ⦃C : Type u⦄ [CommRing C] (u : R →+* C), P (CommRingCat.ofHom u) →
        ∀ (v : C →+* A), v.comp u = f →
          ∃ s : C →+* R, s.comp u = RingHom.id R ∧ f.comp s = v := by
  change P.rlp (CommRingCat.ofHom f) ↔ _
  rw [MorphismProperty.rlp_iff_exists_retraction]
  constructor
  · intro hf C _ u hu v hv
    obtain ⟨s, hs1, hs2⟩ := hf (CommRingCat.ofHom u) hu (CommRingCat.ofHom v)
      (CommRingCat.hom_ext hv)
    exact ⟨s.hom, congrArg CommRingCat.Hom.hom hs1, congrArg CommRingCat.Hom.hom hs2⟩
  · intro hf Z u hu v hv
    obtain ⟨s, hs1, hs2⟩ := hf u.hom hu v.hom (congrArg CommRingCat.Hom.hom hv)
    exact ⟨CommRingCat.ofHom s, CommRingCat.hom_ext hs1, CommRingCat.hom_ext hs2⟩

lemma of_exists_retraction [P.IsStableUnderCobaseChange]
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (h : ∀ ⦃C : Type u⦄ [CommRing C] (u : R →+* C), P (CommRingCat.ofHom u) →
      ∀ (v : C →+* A), v.comp u = f →
        ∃ s : C →+* R, s.comp u = RingHom.id R ∧ f.comp s = v) :
    f.IsHenselianAlong P :=
  iff_exists_retraction.mpr h

/-- Every `P`-morphism `u : R →+* C` over a `P`-Henselian homomorphism `f : R →+* A` admits a
retraction `s : C →+* R` over `A`. -/
lemma exists_retraction [P.IsStableUnderCobaseChange]
    {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R →+* C) (hu : P (CommRingCat.ofHom u)) (v : C →+* A) (hv : v.comp u = f) :
    ∃ s : C →+* R, s.comp u = RingHom.id R ∧ f.comp s = v :=
  iff_exists_retraction.mp hf u hu v hv

/-- **Uniqueness of lifts over `A`** (from `MorphismProperty.eq_of_comp_eq_of_rlp`). -/
theorem eq_of_comp_eq [P.ContainsIdentities] [P.IsStableUnderCobaseChange]
    [P.HasOfPrecompProperty P]
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (g : B →+* C) (hg : P (CommRingCat.ofHom g))
    (s₁ s₂ : C →+* R) (hB : s₁.comp g = s₂.comp g) (hA : f.comp s₁ = f.comp s₂) :
    s₁ = s₂ :=
  congrArg CommRingCat.Hom.hom <|
    MorphismProperty.eq_of_comp_eq_of_rlp hf hg
      (CommRingCat.hom_ext hB) (CommRingCat.hom_ext hA)

/-- **Unique right lifting property against `P`**
(from `MorphismProperty.existsUnique_lift_of_rlp`). -/
theorem existsUnique_lift_of_mem [P.ContainsIdentities] [P.IsStableUnderCobaseChange]
    [P.HasOfPrecompProperty P]
    {R₀ B R A : Type u} [CommRing R₀] [CommRing B] [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R₀ →+* B) (hu : P (CommRingCat.ofHom u))
    (φ : R₀ →+* R) (v : B →+* A) (hsq : v.comp u = f.comp φ) :
    ∃! g : B →+* R, g.comp u = φ ∧ f.comp g = v := by
  obtain ⟨g, ⟨hg1, hg2⟩, hg_uniq⟩ :=
    MorphismProperty.existsUnique_lift_of_rlp hf hu (CommRingCat.hom_ext hsq)
  exact ⟨g.hom, ⟨congrArg CommRingCat.Hom.hom hg1, congrArg CommRingCat.Hom.hom hg2⟩,
    fun g' ⟨hg'1, hg'2⟩ ↦ congrArg CommRingCat.Hom.hom <|
      hg_uniq (CommRingCat.ofHom g') ⟨CommRingCat.hom_ext hg'1, CommRingCat.hom_ext hg'2⟩⟩

/-- Unique retraction for `P`-maps over a `P`-Henselian ring homomorphism `f : R →+* A`. -/
theorem existsUnique_retraction_of_mem [P.ContainsIdentities] [P.IsStableUnderCobaseChange]
    [P.HasOfPrecompProperty P]
    {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R →+* C) (hu : P (CommRingCat.ofHom u))
    (v : C →+* A) (hv : v.comp u = f) :
    ∃! s : C →+* R, s.comp u = RingHom.id R ∧ f.comp s = v :=
  hf.existsUnique_lift_of_mem u hu (RingHom.id R) v (by simpa using hv)

/-- **Right cancellation**: if `g ∘ f` and `g` are `P`-Henselian, then `f` is `P`-Henselian
(from `MorphismProperty.rlp_of_comp`). -/
theorem of_comp [P.ContainsIdentities] [P.IsStableUnderCobaseChange] [P.HasOfPrecompProperty P]
    {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    {f : R →+* S} {g : S →+* A} (hgf : (g.comp f).IsHenselianAlong P) (hg : g.IsHenselianAlong P) :
    f.IsHenselianAlong P :=
  MorphismProperty.rlp_of_comp (f := CommRingCat.ofHom f) (g := CommRingCat.ofHom g) hgf hg

/-- **Uniqueness of lifts from `Ind-P`-maps**
(from `MorphismProperty.eq_of_comp_ind_eq_of_rlp`). -/
theorem eq_of_comp_ind_eq [P.ContainsIdentities] [P.IsStableUnderCobaseChange]
    [P.HasOfPrecompProperty P]
    {R₀ D R A : Type u} [CommRing R₀] [CommRing D] [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R₀ →+* D) (hu : MorphismProperty.ind.{u} P (CommRingCat.ofHom u))
    (g₁ g₂ : D →+* R) (hR₀ : g₁.comp u = g₂.comp u) (hA : f.comp g₁ = f.comp g₂) :
    g₁ = g₂ :=
  congrArg CommRingCat.Hom.hom <|
    MorphismProperty.eq_of_comp_ind_eq_of_rlp hf hu
      (CommRingCat.hom_ext hR₀) (CommRingCat.hom_ext hA)

/-- **Unique right lifting property against `Ind-P`**
(from `MorphismProperty.existsUnique_lift_of_ind_of_rlp`). -/
theorem existsUnique_lift_of_ind [P.ContainsIdentities] [P.IsStableUnderCobaseChange]
    [P.HasOfPrecompProperty P]
    {R₀ D R A : Type u} [CommRing R₀] [CommRing D] [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R₀ →+* D) (hu : MorphismProperty.ind.{u} P (CommRingCat.ofHom u))
    (φ : R₀ →+* R) (v : D →+* A) (hsq : v.comp u = f.comp φ) :
    ∃! g : D →+* R, g.comp u = φ ∧ f.comp g = v := by
  obtain ⟨g, ⟨hg1, hg2⟩, hg_uniq⟩ :=
    MorphismProperty.existsUnique_lift_of_ind_of_rlp hf hu (CommRingCat.hom_ext hsq)
  exact ⟨g.hom, ⟨congrArg CommRingCat.Hom.hom hg1, congrArg CommRingCat.Hom.hom hg2⟩,
    fun g' ⟨hg'1, hg'2⟩ ↦ congrArg CommRingCat.Hom.hom <|
      hg_uniq (CommRingCat.ofHom g') ⟨CommRingCat.hom_ext hg'1, CommRingCat.hom_ext hg'2⟩⟩

/-- Unique retraction for `Ind-P`-maps over a `P`-Henselian ring homomorphism `f : R →+* A`. -/
theorem existsUnique_retraction_of_ind [P.ContainsIdentities] [P.IsStableUnderCobaseChange]
    [P.HasOfPrecompProperty P]
    {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]
    {f : R →+* A} (hf : f.IsHenselianAlong P)
    (u : R →+* D) (hu : MorphismProperty.ind.{u} P (CommRingCat.ofHom u))
    (v : D →+* A) (hv : v.comp u = f) :
    ∃! s : D →+* R, s.comp u = RingHom.id R ∧ f.comp s = v :=
  hf.existsUnique_lift_of_ind u hu (RingHom.id R) v (by simpa using hv)

/-- For any `P`-Henselian ring homomorphism `f : R →+* A` with `isLocalIso ≤ P` (in particular,
any Zariskian or Henselian ring homomorphism), the kernel of `f` lies in the Jacobson radical
of `R`. -/
lemma ker_le_jacobson (hZar : CommRingCat.isLocalIso.{u} ≤ P)
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (hf : f.IsHenselianAlong P) :
    RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R) := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  intro y
  have huy : IsUnit (f (x * y + 1)) := by
    rw [map_add, map_mul, hx, zero_mul, map_one, zero_add]
    exact isUnit_one
  let uy : R →+* Localization.Away (x * y + 1) := algebraMap R (Localization.Away (x * y + 1))
  have hPy : CommRingCat.isLocalIso.{u} (CommRingCat.ofHom uy) := by
    change uy.IsLocalIso
    rw [RingHom.isLocalIso_algebraMap]
    have : Algebra.IsStandardOpenImmersion R (Localization.Away (x * y + 1)) :=
      ⟨x * y + 1, inferInstance⟩
    infer_instance
  let vy : Localization.Away (x * y + 1) →+* A :=
    IsLocalization.Away.lift (x * y + 1) huy
  have hvy : vy.comp uy = f :=
    RingHom.ext fun z ↦ IsLocalization.Away.lift_eq (x * y + 1) huy z
  obtain ⟨sy, hsy, -⟩ := (hf.mono hZar).exists_retraction uy hPy vy hvy
  have hunit : IsUnit (uy (x * y + 1)) := IsLocalization.Away.algebraMap_isUnit (x * y + 1)
  have hmap := hunit.map sy
  rwa [← RingHom.comp_apply, hsy, RingHom.id_apply] at hmap

end RingHom.IsHenselianAlong

namespace RingHom.IsZariskian

/-- The kernel of any Zariskian ring homomorphism lies in the Jacobson radical. -/
lemma ker_le_jacobson {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.IsZariskian) : RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R) :=
  RingHom.IsHenselianAlong.ker_le_jacobson le_rfl hf

/-- If `R → R ⧸ I` is Zariskian, then `I` lies in the Jacobson radical of `R`. -/
lemma le_jacobson_of_quotient {R : Type u} [CommRing R] {I : Ideal R}
    (hI : (Ideal.Quotient.mk I).IsZariskian) : I ≤ Ideal.jacobson (⊥ : Ideal R) := by
  simpa [Ideal.mk_ker] using hI.ker_le_jacobson

end RingHom.IsZariskian

namespace RingHom.IsHenselian

/-- For **any** Henselian ring homomorphism `f : R →+* A`, `(R, RingHom.ker f)` is a Henselian
pair (`HenselianRing R (RingHom.ker f)`). -/
theorem henselianRing_ker {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.IsHenselian) : HenselianRing R (RingHom.ker f) := by
  refine henselian_if_exists_section R (RingHom.ker f)
    (Ideal.jacobson_bot (R := R) ▸ hf.isZariskian.ker_le_jacobson) fun C _ _ _ g ↦ ?_
  let fbar : R ⧸ RingHom.ker f →+* A :=
    Ideal.Quotient.lift (RingHom.ker f) f (fun _ h ↦ h)
  have hfbar_inj : Function.Injective fbar := RingHom.kerLift_injective f
  let v : C →+* A := fbar.comp g.toRingHom
  have hv : v.comp (algebraMap R C) = f :=
    RingHom.ext fun x ↦ by
      change fbar (g (algebraMap R C x)) = f x
      rw [g.commutes]
      rfl
  have hC : CommRingCat.etale.{u} (CommRingCat.ofHom (algebraMap R C)) := by
    change (algebraMap R C).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  obtain ⟨s, hs1, hs2⟩ := hf.exists_retraction (algebraMap R C) hC v hv
  refine ⟨{ toRingHom := s, commutes' := fun x ↦ RingHom.congr_fun hs1 x }, ?_⟩
  ext c
  apply hfbar_inj
  exact RingHom.congr_fun hs2 c

/-- If `Ideal.Quotient.mk I : R →+* R ⧸ I` is Henselian, then `(R, I)` is a Henselian pair. -/
theorem henselianRing_of_quotient {R : Type u} [CommRing R] {I : Ideal R}
    (hI : (Ideal.Quotient.mk I).IsHenselian) : HenselianRing R I := by
  simpa [Ideal.mk_ker] using hI.henselianRing_ker

end RingHom.IsHenselian


lemma CommRingCat.isLocalIso_prod {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra.IsLocalIso A B] [Algebra.IsLocalIso A C] :
    ((algebraMap A B).prod (algebraMap A C)).IsLocalIso := by
  let fam : Fin 2 → Type u := Fin.cases B fun _ ↦ C
  let : ∀ i, CommRing (fam i) :=
    Fin.cases (motive := fun i ↦ CommRing (fam i)) ‹CommRing B› fun _ ↦ ‹CommRing C›
  let : ∀ i, Algebra A (fam i) :=
    Fin.cases (motive := fun i ↦ Algebra A (fam i)) ‹Algebra A B› fun _ ↦ ‹Algebra A C›
  have : ∀ i, Algebra.IsLocalIso A (fam i) :=
    Fin.cases (motive := fun i ↦ Algebra.IsLocalIso A (fam i)) ‹_› fun _ ↦ ‹_›
  have : Algebra.IsLocalIso A (∀ i, fam i) := Algebra.IsLocalIso.pi_of_finite A fam
  have : Algebra.IsLocalIso A (B × C) :=
    Algebra.IsLocalIso.of_algEquiv (AlgEquiv.piFinTwo A fam)
  exact RingHom.isLocalIso_algebraMap.mpr inferInstance


private def idempotentProdHom {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) {e : A} (he : IsIdempotentElem e) : R × R →+* A where
  toFun p := e * f p.1 + (1 - e) * f p.2
  map_one' := by simp
  map_mul' p q := by
    have he2 : e * e = e := he.eq
    have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he2, sub_self]
    have h1e : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc e * (f p.1 * f q.1) + (1 - e) * (f p.2 * f q.2)
        = (e * e) * (f p.1 * f q.1) + (e * (1 - e)) * (f p.1 * f q.2 + f p.2 * f q.1) +
            ((1 - e) * (1 - e)) * (f p.2 * f q.2) := by rw [he2, he1, h1e]; ring
      _ = (e * f p.1 + (1 - e) * f p.2) * (e * f q.1 + (1 - e) * f q.2) := by ring
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring

namespace RingHom.IsZariskian

/-- For **any** Zariskian ring homomorphism `f : R →+* A`, every idempotent of `A` lifts
**uniquely** to an idempotent of `R`. -/
theorem existsUnique_idempotent_lift {R A : Type u} [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsZariskian) {eA : A} (heA : IsIdempotentElem eA) :
    ∃! e : R, IsIdempotentElem e ∧ f e = eA := by
  let u : R →+* R × R := (algebraMap R R).prod (algebraMap R R)
  have hP : CommRingCat.isLocalIso.{u} (CommRingCat.ofHom u) := by
    change u.IsLocalIso
    exact CommRingCat.isLocalIso_prod
  let v : R × R →+* A := idempotentProdHom f heA
  have hv : v.comp u = f := RingHom.ext fun x ↦ by
    change eA * f x + (1 - eA) * f x = f x
    ring
  obtain ⟨s, ⟨hsu, hfs⟩, hs_uniq⟩ := hf.existsUnique_retraction_of_mem u hP v hv
  refine ⟨s (1, 0), ⟨?_, ?_⟩, ?_⟩
  · change s (1, 0) * s (1, 0) = s (1, 0)
    rw [← map_mul]; simp
  · have h := RingHom.congr_fun hfs (1, 0)
    simpa [v, idempotentProdHom] using h
  · intro e' ⟨he'_idem, he'_f⟩
    let s' : R × R →+* R := idempotentProdHom (RingHom.id R) he'_idem
    have hs'_eq : s' = s := hs_uniq s'
      ⟨RingHom.ext fun x ↦ by change e' * x + (1 - e') * x = x; ring,
       RingHom.ext fun p ↦ by
         change f (e' * p.1 + (1 - e') * p.2) = eA * f p.1 + (1 - eA) * f p.2
         simp [he'_f]⟩
    have h10 := RingHom.congr_fun hs'_eq (1, 0)
    simpa [s', idempotentProdHom] using h10


end RingHom.IsZariskian

/-! ## Section 7: Special cases — local rings, Henselian local rings, and Henselian pairs -/

section SpecialCases

/-- Every local ring `R` is **Zariskian** along its residue map `R →+* κ(R)`. -/
theorem IsLocalRing.isZariskian_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    (IsLocalRing.residue R).IsZariskian := by
  refine RingHom.IsHenselianAlong.of_exists_retraction fun C _ u hu v hv ↦ ?_
  let q : Ideal C := RingHom.ker v
  have : q.IsPrime := RingHom.ker_isPrime v
  have hcomap : q.comap u = IsLocalRing.maximalIdeal R := by
    ext x
    change v (u x) = 0 ↔ x ∈ IsLocalRing.maximalIdeal R
    rw [← RingHom.comp_apply, hv, IsLocalRing.residue_eq_zero_iff]
  have hu_loc : u.IsLocalIso := hu
  have hbij_stalk : Function.Bijective (Localization.localRingHom (q.comap u) q u rfl) :=
    (RingHom.IsLocalIso.bijectiveOnStalks hu_loc) q
  let eLocR : R ≃+* Localization.AtPrime (q.comap u) :=
    (IsLocalization.atUnits R (q.comap u).primeCompl (S := Localization.AtPrime (q.comap u))
      (fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp (hcomap ▸ hx))).toRingEquiv
  let e : R ≃+* Localization.AtPrime q :=
    eLocR.trans (RingEquiv.ofBijective _ hbij_stalk)
  have he_apply : ∀ r : R, e r = algebraMap C (Localization.AtPrime q) (u r) := by
    intro r
    change Localization.localRingHom (q.comap u) q u rfl
      (algebraMap R (Localization.AtPrime (q.comap u)) r) = _
    exact Localization.localRingHom_to_map _ _ _ _ r
  let s : C →+* R := e.symm.toRingHom.comp (algebraMap C (Localization.AtPrime q))
  have hsu : s.comp u = RingHom.id R := by
    ext r
    change e.symm (algebraMap C (Localization.AtPrime q) (u r)) = r
    rw [← he_apply r, e.symm_apply_apply]
  have hres_s : (IsLocalRing.residue R).comp s = v := by
    let vLoc : Localization.AtPrime q →+* IsLocalRing.ResidueField R :=
      IsLocalization.lift (M := q.primeCompl) (g := v) (fun ⟨c, hc⟩ ↦
        isUnit_iff_ne_zero.mpr (by exact hc))
    have hvLoc_alg : ∀ c : C, vLoc (algebraMap C (Localization.AtPrime q) c) = v c :=
      fun c ↦ IsLocalization.lift_eq _ c
    have hvLoc_e : ∀ r : R, vLoc (e r) = IsLocalRing.residue R r := by
      intro r
      rw [he_apply r, hvLoc_alg, ← RingHom.comp_apply, hv]
    ext c
    change IsLocalRing.residue R (e.symm (algebraMap C (Localization.AtPrime q) c)) = v c
    rw [← hvLoc_e, e.apply_symm_apply, hvLoc_alg]
  exact ⟨s, hsu, hres_s⟩

/-- For a Henselian pair `(R, I)`, every standard étale `R`-algebra with a section over `R ⧸ I`
admits a section over `R` lifting it. -/
theorem HenselianRing.exists_retraction_of_standardEtale {R : Type u} [CommRing R] {I : Ideal R}
    [HenselianRing R I] (P : StandardEtalePair R)
    (v : P.Ring →ₐ[R] R ⧸ I) :
    ∃ s : P.Ring →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp s = v := by
  have hx : P.HasMap (v P.X) := P.hasMap_X.map v
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (I := I) (v P.X)
  have key : ∀ (x : R) (q : Polynomial R),
      Polynomial.aeval (Ideal.Quotient.mk I x) q = Ideal.Quotient.mk I (q.eval x) := fun x q ↦
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x q
  have hf0 : P.f.eval a₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← key, ha₀]
    exact hx.1
  have hf' : IsUnit (Ideal.Quotient.mk I (P.f.derivative.eval a₀)) := by
    rw [← key, ha₀]
    exact hx.isUnit_derivative_f
  obtain ⟨a, hroot, hsub⟩ := HenselianRing.is_henselian P.f P.monic_f a₀ hf0 hf'
  have hmk : Ideal.Quotient.mk I a = v P.X := by
    rw [← ha₀, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hsub
  have ha : P.HasMap a := by
    refine ⟨?_, ?_⟩
    · rwa [show Polynomial.aeval a P.f = P.f.eval a from
        congrFun (Polynomial.coe_aeval_eq_eval a) _]
    · rw [show Polynomial.aeval a P.g = P.g.eval a from
        congrFun (Polynomial.coe_aeval_eq_eval a) _]
      have hloc : IsLocalHom (Ideal.Quotient.mk I) :=
        isLocalHom_of_le_jacobson HenselianRing.jac
      refine hloc.map_nonunit _ ?_
      rw [← key a P.g, hmk]
      exact hx.2
  refine ⟨P.lift a ha, ?_⟩
  refine P.hom_ext ?_
  change Ideal.Quotient.mk I (P.lift a ha P.X) = v P.X
  rw [P.lift_X, hmk]

/-- **Henselian local rings as a special case**: a local ring `R` is Henselian if and only if
its residue map `IsLocalRing.residue R : R →+* IsLocalRing.ResidueField R` is Henselian. -/
theorem HenselianLocalRing.iff_isHenselian_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    HenselianLocalRing R ↔ (IsLocalRing.residue R).IsHenselian := by
  constructor
  · intro _
    refine RingHom.IsHenselianAlong.of_exists_retraction fun C _ u hu v hv ↦ ?_
    let : Algebra R C := u.toAlgebra
    have : Algebra.Etale R C := hu
    let q : Ideal C := RingHom.ker v
    have : q.IsPrime := RingHom.ker_isPrime v
    have : Algebra.IsEtaleAt R q :=
      inferInstanceAs (Algebra.FormallyEtale R (Localization q.primeCompl))
    obtain ⟨h, hhq, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q
    have hu_pow : ∀ y : Submonoid.powers h, IsUnit (v y) := by
      rintro ⟨y, n, rfl⟩
      rw [map_pow]
      refine IsUnit.pow _ (isUnit_iff_ne_zero.mpr fun e ↦ hhq (RingHom.mem_ker.mpr e))
    let vAlg : C →ₐ[R] IsLocalRing.ResidueField R :=
      { toRingHom := v, commutes' := fun r ↦ RingHom.congr_fun hv r }
    let vLoc : Localization.Away h →ₐ[R] IsLocalRing.ResidueField R :=
      IsLocalization.liftAlgHom (M := Submonoid.powers h) (f := vAlg) hu_pow
    obtain ⟨Pres⟩ := hstd.nonempty_standardEtalePresentation
    obtain ⟨s₀, hs₀⟩ := HenselianRing.exists_retraction_of_standardEtale Pres.P
      (vLoc.comp Pres.equivRing.symm.toAlgHom)
    let σ : C →ₐ[R] R :=
      (s₀.comp Pres.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom R C (Localization.Away h))
    refine ⟨σ.toRingHom, σ.comp_algebraMap, ?_⟩
    ext c
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
      (s₀ (Pres.equivRing (algebraMap C (Localization.Away h) c))) = v c
    have hstep := AlgHom.congr_fun hs₀ (Pres.equivRing (algebraMap C (Localization.Away h) c))
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
      (s₀ (Pres.equivRing (algebraMap C (Localization.Away h) c))) =
      vLoc (Pres.equivRing.symm (Pres.equivRing (algebraMap C (Localization.Away h) c))) at hstep
    rw [Pres.equivRing.symm_apply_apply] at hstep
    exact hstep.trans (IsLocalization.lift_eq hu_pow c)
  · intro h
    have : HenselianRing R (IsLocalRing.maximalIdeal R) := h.henselianRing_of_quotient
    exact HenselianLocalRing.mk fun f hf a₀ hmem hunit ↦
      HenselianRing.is_henselian f hf a₀ hmem (hunit.map _)

/-- Any ring homomorphism `k →+* K` from a separably closed field `k` to a field `K` is
Henselian. -/
theorem Field.isHenselian_of_isSepClosed {k K : Type u} [Field k] [IsSepClosed k] [Field K]
    (f : k →+* K) : f.IsHenselian := by
  classical
  refine RingHom.IsHenselianAlong.of_exists_retraction fun C _ u hu v hv ↦ ?_
  let : Algebra k C := u.toAlgebra
  let : Algebra k K := f.toAlgebra
  have : Algebra.Etale k C := hu
  let vAlg : C →ₐ[k] K :=
    { toRingHom := v
      commutes' := fun x ↦ RingHom.congr_fun hv x }
  have hmem : ∀ c : C, ∃ x : k, f x = v c := by
    intro c
    have hsep : IsSeparable k (v c) :=
      IsSeparable.of_algHom_etale_to_isLocalRing k C K vAlg c
    have hirr : Irreducible (minpoly k (v c)) := minpoly.irreducible hsep.isIntegral
    have hsplit : (minpoly k (v c)).Splits := IsSepClosed.splits_of_separable _ hsep
    obtain ⟨x, hx⟩ := hsplit.exists_eval_eq_zero (by
      have hpos : 0 < (minpoly k (v c)).natDegree := minpoly.natDegree_pos hsep.isIntegral
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hsep.isIntegral)]
      exact_mod_cast hpos.ne')
    have hdvd : Polynomial.X - Polynomial.C x ∣ minpoly k (v c) :=
      Polynomial.dvd_iff_isRoot.mpr hx
    have hassoc : Associated (Polynomial.X - Polynomial.C x) (minpoly k (v c)) :=
      ((hirr.dvd_iff.mp hdvd).resolve_left (Polynomial.irreducible_X_sub_C x).not_isUnit).symm
    have heq : Polynomial.X - Polynomial.C x = minpoly k (v c) :=
      Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C x)
        (minpoly.monic hsep.isIntegral) hassoc
    have h0 : Polynomial.aeval (v c) (Polynomial.X - Polynomial.C x) = 0 := by
      rw [heq]; exact minpoly.aeval k (v c)
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
    exact ⟨x, h0.symm⟩
  let sFun : C → k := fun c ↦ (hmem c).choose
  have hs_spec : ∀ c : C, f (sFun c) = v c := fun c ↦ (hmem c).choose_spec
  let s : C →+* k :=
    { toFun := sFun
      map_one' := f.injective (by rw [hs_spec, map_one, map_one])
      map_mul' := fun a b ↦ f.injective (by rw [map_mul, hs_spec, hs_spec, hs_spec, map_mul])
      map_zero' := f.injective (by rw [hs_spec, map_zero, map_zero])
      map_add' := fun a b ↦ f.injective (by rw [map_add, hs_spec, hs_spec, hs_spec, map_add]) }
  refine ⟨s, ?_, ?_⟩
  · ext x
    apply f.injective
    change f (sFun (u x)) = f x
    rw [hs_spec, ← RingHom.comp_apply, hv]
  · ext c
    exact hs_spec c


/-- **Coprime factorization lifting along any Henselian ring homomorphism**: if `f : R →+* A`
is Henselian, then any coprime factorization `p.map f = g * h` of a monic polynomial `p : R[X]`
into monic polynomials `g, h : A[X]` lifts uniquely to a coprime factorization `p = p₁ * p₂`
in `R[X]`. -/
theorem RingHom.IsHenselian.existsUnique_monic_mul_of_map_eq_mul
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (hf : f.IsHenselian)
    {p : Polynomial R} (hp : p.Monic) {g h : Polynomial A}
    (hg : g.Monic) (hh : h.Monic) (hmul : p.map f = g * h) (hco : IsCoprime g h) :
    ∃! pair : Polynomial R × Polynomial R,
      pair.1.Monic ∧ pair.2.Monic ∧ p = pair.1 * pair.2 ∧
        IsCoprime pair.1 pair.2 ∧ pair.1.map f = g ∧ pair.2.map f = h := by
  by_cases hA : Subsingleton A
  · have hker : (1 : R) ∈ RingHom.ker f := by
      rw [RingHom.mem_ker]
      exact Subsingleton.elim _ _
    have hjac : (1 : R) ∈ Ideal.jacobson (⊥ : Ideal R) :=
      hf.isZariskian.ker_le_jacobson hker
    have h01 : (0 : R) = 1 := by
      have h := Ring.mem_jacobson_iff.mp (Ideal.jacobson_bot (R := R) ▸ hjac) (-1)
      rw [one_mul, neg_add_cancel] at h
      exact isUnit_zero_iff.mp h
    have : Subsingleton R := subsingleton_of_zero_eq_one h01
    refine ⟨(0, 0), ⟨Polynomial.monic_of_subsingleton _, Polynomial.monic_of_subsingleton _,
      Subsingleton.elim _ _, ⟨0, 0, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  let : Algebra R A := f.toAlgebra
  have hdeg : p.natDegree = g.natDegree + h.natDegree := by
    have := congrArg Polynomial.natDegree hmul
    rwa [hp.natDegree_map, hg.natDegree_mul hh] at this
  let pM : Polynomial.MonicDegreeEq R p.natDegree := Polynomial.MonicDegreeEq.mk p hp rfl
  let gM : Polynomial.MonicDegreeEq A g.natDegree := Polynomial.MonicDegreeEq.mk g hg rfl
  let hM : Polynomial.MonicDegreeEq A h.natDegree := Polynomial.MonicDegreeEq.mk h hh rfl
  let U := Polynomial.UniversalCoprimeFactorizationRing g.natDegree h.natDegree hdeg pM
  let v : U →ₐ[R] A :=
    (Polynomial.UniversalCoprimeFactorizationRing.homEquiv A g.natDegree h.natDegree hdeg pM).symm
      ⟨(gM, hM), hmul.symm, hco⟩
  have hU : CommRingCat.etale.{u} (CommRingCat.ofHom (algebraMap R U)) := by
    change (algebraMap R U).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  obtain ⟨s, ⟨hs1, hs2⟩, hs_uniq⟩ := hf.existsUnique_retraction_of_mem (algebraMap R U) hU
    v.toRingHom v.comp_algebraMap
  let sAlg : U →ₐ[R] R := { toRingHom := s, commutes' := fun r ↦ RingHom.congr_fun hs1 r }
  let res := Polynomial.UniversalCoprimeFactorizationRing.homEquiv R
    g.natDegree h.natDegree hdeg pM sAlg
  have hmap : (Polynomial.UniversalCoprimeFactorizationRing.homEquiv A
      g.natDegree h.natDegree hdeg pM ((Algebra.ofId R A).comp sAlg)) =
      ⟨(gM, hM), hmul.symm, hco⟩ := by
    have hcomp : (Algebra.ofId R A).comp sAlg = v := AlgHom.toRingHom_injective hs2
    rw [hcomp]
    exact Equiv.apply_symm_apply _ _
  have hmap1 : res.val.1.val.map f = g := by
    have h1 := congrArg (fun x ↦ x.val.1.val) hmap
    rw [Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_fst] at h1
    exact h1
  have hmap2 : res.val.2.val.map f = h := by
    have h2 := congrArg (fun x ↦ x.val.2.val) hmap
    rw [Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_snd] at h2
    exact h2
  have hres_mul : p = res.val.1.val * res.val.2.val := by
    have h := res.property.1
    simpa [pM] using h.symm
  refine ⟨(res.val.1.val, res.val.2.val),
    ⟨res.val.1.monic, res.val.2.monic, hres_mul, res.property.2, hmap1, hmap2⟩, ?_⟩
  rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂, hp_eq, hp_co, hp₁_map, hp₂_map⟩
  have hd₁ : p₁.natDegree = g.natDegree := by
    rw [← hp₁.natDegree_map f, hp₁_map]
  have hd₂ : p₂.natDegree = h.natDegree := by
    rw [← hp₂.natDegree_map f, hp₂_map]
  let p₁M : Polynomial.MonicDegreeEq R g.natDegree := Polynomial.MonicDegreeEq.mk p₁ hp₁ hd₁
  let p₂M : Polynomial.MonicDegreeEq R h.natDegree := Polynomial.MonicDegreeEq.mk p₂ hp₂ hd₂
  have hp_eq' : p₁M.val * p₂M.val = pM.val.map (algebraMap R R) := by
    simpa [p₁M, p₂M, pM] using hp_eq.symm
  let tData : { x : Polynomial.MonicDegreeEq R g.natDegree × Polynomial.MonicDegreeEq R h.natDegree
      // x.1.val * x.2.val = pM.val.map (algebraMap R R) ∧ IsCoprime x.1.val x.2.val } :=
    ⟨(p₁M, p₂M), hp_eq', hp_co⟩
  let tAlg : U →ₐ[R] R :=
    (Polynomial.UniversalCoprimeFactorizationRing.homEquiv R
      g.natDegree h.natDegree hdeg pM).symm tData
  have ht_comp : (Algebra.ofId R A).comp tAlg = v := by
    apply (Polynomial.UniversalCoprimeFactorizationRing.homEquiv A
      g.natDegree h.natDegree hdeg pM).injective
    rw [Equiv.apply_symm_apply]
    ext1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have h1 := congrArg Subtype.val
        (Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_fst
          (m := g.natDegree) (k := h.natDegree) (hn := hdeg) (p := pM)
          (f := tAlg) (g := Algebra.ofId R A))
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans hp₁_map
    · have h2 := congrArg Subtype.val
        (Polynomial.UniversalCoprimeFactorizationRing.homEquiv_comp_snd
          (m := g.natDegree) (k := h.natDegree) (hn := hdeg) (p := pM)
          (f := tAlg) (g := Algebra.ofId R A))
      rw [Equiv.apply_symm_apply] at h2
      exact h2.trans hp₂_map
  have ht_eq : tAlg.toRingHom = s :=
    hs_uniq tAlg.toRingHom ⟨tAlg.comp_algebraMap, congrArg AlgHom.toRingHom ht_comp⟩
  have htAlg_eq : tAlg = sAlg := AlgHom.toRingHom_injective ht_eq
  have heq_res : tData = res := (Equiv.symm_apply_eq _).mp htAlg_eq
  exact Prod.ext (congrArg (fun x ↦ x.val.1.val) heq_res) (congrArg (fun x ↦ x.val.2.val) heq_res)

end SpecialCases

end
