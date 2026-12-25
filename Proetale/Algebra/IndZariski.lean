/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.Flat
import Proetale.Algebra.Etale
import Proetale.Algebra.FaithfullyFlat
import Proetale.Algebra.Ind
import Proetale.Algebra.StalkIso
import Proetale.Mathlib.Algebra.Algebra.Pi
import Proetale.Mathlib.Algebra.Category.CommAlgCat.Limits

/-!
# Ind-Zariski algebras and ring homomorphisms

In this file we define ind-Zariski algebras and ring homomorphisms, and prove that local
isomorphisms pre-ind-spread along filtered colimits, so ind-Zariski maps are stable under
composition.
-/
universe u

open CategoryTheory Limits

section ColimitPresentationHelpers

namespace CategoryTheory.Limits.ColimitPresentation

variable {R : Type u} [CommRing R] {X : CommAlgCat.{u} R}
variable {ι : Type u} [SmallCategory ι]

/-- For a colimit presentation in `CommAlgCat R`, the colimit injection at the target composed
with the diagram map equals the colimit injection at the source. -/
@[simp]
lemma ι_app_diag_map_apply (P : ColimitPresentation ι X) {i j : ι} (f : i ⟶ j) (x : P.diag.obj i) :
    (P.ι.app j).hom ((P.diag.map f).hom x) = (P.ι.app i).hom x :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (P.w f)) x

variable {S : Type u} [CommRing S] [Algebra R S] in
/-- For a colimit presentation of `S` as a colimit of `R`-algebras, the colimit injection at `i`
sends the image of `r : R` in the `i`-th object of the diagram to the image of `r` in `S`. -/
lemma ι_app_algebraMap_apply (P : ColimitPresentation ι (CommAlgCat.of R S)) (i : ι) (r : R) :
    (P.ι.app i).hom (algebraMap R (P.diag.obj i) r) = algebraMap R S r :=
  (P.ι.app i).hom.commutes r

end CategoryTheory.Limits.ColimitPresentation

namespace Localization.AtPrime

section ColimitPresentation

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type u} [SmallCategory ι]
  (P : ColimitPresentation ι (CommAlgCat.of R S))

/-- The contraction of an ideal `p` of the colimit `S` to a constituent `P.diag.obj i`. -/
noncomputable def contractionIdeal (p : Ideal S) (i : ι) : Ideal (P.diag.obj i) :=
  p.comap (P.ι.app i).hom.toRingHom

instance contractionIdeal.isPrime (p : Ideal S) [p.IsPrime] (i : ι) :
    (contractionIdeal P p i).IsPrime :=
  Ideal.IsPrime.comap _

@[simp]
lemma contractionIdeal_comap_algebraMap (p : Ideal S) (i : ι) :
    (contractionIdeal P p i).comap (algebraMap R (P.diag.obj i)) =
      p.comap (algebraMap R S) := by
  symm
  ext r
  simp only [Ideal.mem_comap, contractionIdeal,
    ← ColimitPresentation.ι_app_algebraMap_apply P i r]
  rfl

variable (p : Ideal S) [p.IsPrime] [IsFiltered ι]

/-- Every element of `Localization.AtPrime p` lifts to an element of
`Localization.AtPrime (contractionIdeal P p i)` for some `i : ι`. -/
lemma exists_localRingHom_eq (z : Localization.AtPrime p) :
    ∃ (i : ι) (zᵢ : Localization.AtPrime (contractionIdeal P p i)),
      Localization.localRingHom (contractionIdeal P p i) p
        (P.ι.app i).hom.toRingHom rfl zᵢ = z := by
  obtain ⟨⟨s, u, hu⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  obtain ⟨i₁, s₀, hs₀⟩ := Concrete.isColimit_exists_rep _ P.isColimit s
  obtain ⟨i₂, u₀, hu₀⟩ := Concrete.isColimit_exists_rep _ P.isColimit u
  let i : ι := IsFiltered.max i₁ i₂
  let s' : P.diag.obj i := (P.diag.map (IsFiltered.leftToMax i₁ i₂)).hom s₀
  let u' : P.diag.obj i := (P.diag.map (IsFiltered.rightToMax i₁ i₂)).hom u₀
  have hs' : (P.ι.app i).hom s' = s :=
    (ColimitPresentation.ι_app_diag_map_apply P (IsFiltered.leftToMax i₁ i₂) s₀).trans hs₀
  have hu' : (P.ι.app i).hom u' = u :=
    (ColimitPresentation.ι_app_diag_map_apply P (IsFiltered.rightToMax i₁ i₂) u₀).trans hu₀
  have hu'_mem : u' ∈ (contractionIdeal P p i).primeCompl := fun hmem ↦ hu (hu' ▸ hmem)
  refine ⟨i, IsLocalization.mk' _ s' ⟨u', hu'_mem⟩, ?_⟩
  rw [Localization.localRingHom_mk']
  exact congrArg₂ (IsLocalization.mk' _) hs' (Subtype.ext hu')

/-- If two elements of `Localization.AtPrime (p.comap (algebraMap R S))` have equal images in
`Localization.AtPrime p`, they have equal images in `Localization.AtPrime (contractionIdeal P p j)`
for some `j : ι`. -/
lemma exists_localRingHom_eq_of_localRingHom_eq
    (x y : Localization.AtPrime (p.comap (algebraMap R S)))
    (hxy : Localization.localRingHom (p.comap (algebraMap R S)) p (algebraMap R S) rfl x =
        Localization.localRingHom (p.comap (algebraMap R S)) p (algebraMap R S) rfl y) :
    ∃ (j : ι),
      Localization.localRingHom (p.comap (algebraMap R S)) (contractionIdeal P p j)
          (algebraMap R (P.diag.obj j)) (contractionIdeal_comap_algebraMap P p j).symm x =
        Localization.localRingHom (p.comap (algebraMap R S)) (contractionIdeal P p j)
          (algebraMap R (P.diag.obj j)) (contractionIdeal_comap_algebraMap P p j).symm y := by
  obtain ⟨⟨r₁, s₁, hs₁⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (p.comap (algebraMap R S)).primeCompl x
  obtain ⟨⟨r₂, s₂, hs₂⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (p.comap (algebraMap R S)).primeCompl y
  rw [Localization.localRingHom_mk', Localization.localRingHom_mk'] at hxy
  obtain ⟨⟨c, hcp⟩, hc⟩ := (IsLocalization.eq (S := Localization.AtPrime p)).mp hxy
  obtain ⟨i₀, c', hc'⟩ := Concrete.isColimit_exists_rep _ P.isColimit c
  have hkey :
      (P.ι.app i₀).hom (c' * (algebraMap R (P.diag.obj i₀) s₂ *
          algebraMap R (P.diag.obj i₀) r₁)) =
      (P.ι.app i₀).hom (c' * (algebraMap R (P.diag.obj i₀) s₁ *
          algebraMap R (P.diag.obj i₀) r₂)) := by
    simp only [map_mul, (P.ι.app i₀).hom.commutes, hc']
    exact hc
  obtain ⟨j, fij, hjeq⟩ := (IsColimit.eq_iff' P.isColimit _ _).mp hkey
  refine ⟨j, ?_⟩
  let cj : P.diag.obj j := (P.diag.map fij).hom c'
  have hcj_to_c : (P.ι.app j).hom cj = c :=
    (ColimitPresentation.ι_app_diag_map_apply P fij c').trans hc'
  have hcj_mem : cj ∈ (contractionIdeal P p j).primeCompl := fun hmem ↦ hcp (hcj_to_c ▸ hmem)
  rw [Localization.localRingHom_mk', Localization.localRingHom_mk', IsLocalization.eq]
  refine ⟨⟨cj, hcj_mem⟩, ?_⟩
  have hjeq' :
      (P.diag.map fij).hom
        (c' * (algebraMap R (P.diag.obj i₀) s₂ * algebraMap R (P.diag.obj i₀) r₁)) =
      (P.diag.map fij).hom
        (c' * (algebraMap R (P.diag.obj i₀) s₁ * algebraMap R (P.diag.obj i₀) r₂)) := hjeq
  simpa only [map_mul, AlgHom.commutes] using hjeq'

end ColimitPresentation

end Localization.AtPrime

namespace Algebra.BijectiveOnStalks

section ColimitPresentation

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type u} [SmallCategory ι] [IsFiltered ι]
  (P : ColimitPresentation ι (CommAlgCat.of R S))

open Localization.AtPrime

/-- If `S` is a filtered colimit of `R`-algebras `Aᵢ` and each `R → Aᵢ` is bijective on stalks,
then so is `R → S`. -/
lemma of_colimitPresentation
    (h : ∀ i, Algebra.BijectiveOnStalks R (P.diag.obj i)) :
    Algebra.BijectiveOnStalks R S := by
  refine ⟨fun p hp ↦ ⟨?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨j, hxy_j⟩ := exists_localRingHom_eq_of_localRingHom_eq P p x y hxy
    exact ((RingHom.bijectiveOnStalks_algebraMap.mpr (h j)).localRingHom_of_eq
      (contractionIdeal_comap_algebraMap P p j).symm).1 hxy_j
  · intro z
    obtain ⟨i, zᵢ, rfl⟩ := exists_localRingHom_eq P p z
    obtain ⟨w, rfl⟩ :=
      ((RingHom.bijectiveOnStalks_algebraMap.mpr (h i)).localRingHom_of_eq
        (contractionIdeal_comap_algebraMap P p i).symm).2 zᵢ
    refine ⟨w, ?_⟩
    obtain ⟨⟨r, s, hs⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (p.comap (algebraMap R S)).primeCompl w
    rw [Localization.localRingHom_mk', Localization.localRingHom_mk',
      Localization.localRingHom_mk']
    exact congrArg₂ (IsLocalization.mk' _)
      (ColimitPresentation.ι_app_algebraMap_apply P i r).symm
      (Subtype.ext (ColimitPresentation.ι_app_algebraMap_apply P i s).symm)

end ColimitPresentation

end Algebra.BijectiveOnStalks

end ColimitPresentationHelpers

variable (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]

section Algebra

variable [Algebra R S] [Algebra R T]

/-- The object property on commutative `R`-algebras of being a local isomorphism. -/
def CommAlgCat.isLocalIso : ObjectProperty (CommAlgCat.{u} R) :=
  fun S ↦ Algebra.IsLocalIso R S

/-- The object property on commutative `R`-algebras of being finitely presented. -/
def CommAlgCat.finitePresentation : ObjectProperty (CommAlgCat.{u} R) :=
  fun S ↦ RingHom.FinitePresentation (algebraMap R S)

lemma CommAlgCat.isLocalIso_eq : isLocalIso R = RingHom.toObjectProperty RingHom.IsLocalIso R := by
  ext S
  exact RingHom.isLocalIso_algebraMap.symm

instance : (CommAlgCat.isLocalIso R).IsClosedUnderIsomorphisms := by
  rw [CommAlgCat.isLocalIso_eq]
  exact RingHom.IsLocalIso.respectsIso.isClosedUnderIsomorphisms_toObjectProperty R

instance : (CommAlgCat.isLocalIso R).IsClosedUnderFiniteProducts :=
  .of_isClosedUnderLimitsOfShape fun ι ↦ by
    intro
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro X ⟨F, hF⟩
    let S : ι → CommAlgCat.{u} R := fun i ↦ F.obj ⟨i⟩
    let natIso : F ≅ Discrete.functor S := Discrete.natIso (fun i ↦ Iso.refl _)
    let isoPi : (CommAlgCat.piFan S).pt ≅ limit (Discrete.functor S) :=
      (limit.isoLimitCone ⟨CommAlgCat.piFan S, CommAlgCat.isLimitPiFan S⟩).symm
    let isoLim : limit (Discrete.functor S) ≅ limit F :=
      (HasLimit.isoOfNatIso natIso).symm
    apply (CommAlgCat.isLocalIso R).prop_of_iso (isoPi ≪≫ isoLim)
    have inst (i : ι) : Algebra.IsLocalIso R (S i) := hF ⟨i⟩
    exact Algebra.IsLocalIso.pi_of_finite R (fun i ↦ S i)

/-- Étaleness is local on the target: if `s` spans the unit ideal of `S` and every
`Localization.Away g` for `g ∈ s` is étale over `R`, then `S` is étale over `R`. -/
lemma Algebra.Etale.of_span_eq_top_target (s : Set S) (hs : Ideal.span s = ⊤)
    (h : ∀ g ∈ s, Algebra.Etale R (Localization.Away g)) : Algebra.Etale R S := by
  rw [← RingHom.etale_algebraMap]
  refine RingHom.Etale.ofLocalizationSpanTarget (algebraMap R S) s hs fun ⟨g, hg⟩ ↦ ?_
  have : Algebra.Etale R (Localization.Away g) := h g hg
  rw [← IsScalarTower.algebraMap_eq R S (Localization.Away g)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- Local isomorphisms of `R`-algebras are étale. -/
lemma Algebra.IsLocalIso.etale [Algebra.IsLocalIso R S] : Algebra.Etale R S :=
  Algebra.Etale.of_span_eq_top_target R S _
    (Algebra.IsLocalIso.span_isStandardOpenImmersion_eq_top R S) fun g hg ↦ by
      obtain ⟨r, _⟩ := hg.exists_away
      exact Algebra.Etale.of_isLocalizationAway r

/-- A local isomorphism of `R`-algebras is finitely presented. -/
lemma Algebra.IsLocalIso.finitePresentation [Algebra.IsLocalIso R S] :
    Algebra.FinitePresentation R S := by
  have := Algebra.IsLocalIso.etale R S
  infer_instance

/-- Finitely presented `R`-algebras are finitely presentable objects in `CommAlgCat R`. -/
lemma CommAlgCat.finitePresentation_le_isFinitelyPresentable :
    CommAlgCat.finitePresentation R ≤
      ObjectProperty.isFinitelyPresentable.{u} (CommAlgCat.{u} R) := by
  intro S hS
  have hunder : IsFinitelyPresentable.{u} ((commAlgCatEquivUnder (.of R)).functor.obj S) :=
    CommRingCat.isFinitelyPresentable_under _ _ hS
  have : Fact (Cardinal.aleph0 : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  exact (isCardinalPresentable_iff_of_isEquivalence (X := S) (κ := .aleph0)
    (commAlgCatEquivUnder (.of R)).functor).mp hunder

/-- Local isomorphisms are finitely presentable in `CommAlgCat R`. -/
lemma CommAlgCat.isLocalIso_le_isFinitelyPresentable :
    CommAlgCat.isLocalIso R ≤
      ObjectProperty.isFinitelyPresentable.{u} (CommAlgCat.{u} R) := fun S hS ↦
  have : Algebra.IsLocalIso R S := hS
  have := Algebra.IsLocalIso.finitePresentation R S
  CommAlgCat.finitePresentation_le_isFinitelyPresentable R S
    (RingHom.finitePresentation_algebraMap.mpr ‹_›)

/-- An algebra is ind-Zariski if it can be written as the filtered colimit of locally isomorphic
algebras. -/
@[stacks 096N, mk_iff]
class Algebra.IndZariski (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  exists_colimitPresentation : ∃ (ι : Type u) (_ : SmallCategory ι) (_ : IsFiltered ι)
    (P : ColimitPresentation ι (CommAlgCat.of R S)),
    ∀ (i : ι), Algebra.IsLocalIso R (P.diag.obj i)

namespace Algebra.IndZariski

lemma iff_ind_isLocalIso :
    Algebra.IndZariski R S ↔ ObjectProperty.ind.{u} (CommAlgCat.isLocalIso R) (.of R S) :=
  Algebra.indZariski_iff R S

lemma of_equiv (e : S ≃ₐ[R] T) [IndZariski R S] : IndZariski R T := by
  rwa [iff_ind_isLocalIso, (CommAlgCat.isLocalIso R).ind.prop_iff_of_iso (CommAlgCat.isoMk e.symm),
    ← iff_ind_isLocalIso]

instance pi {ι : Type u} [_root_.Finite ι] (S : ι → Type u) [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] [∀ i, Algebra.IndZariski R (S i)] : Algebra.IndZariski R (∀ i, S i) := by
  rw [iff_ind_isLocalIso]
  apply ObjectProperty.LimitOfShape.prop (J := Discrete ι)
  refine ⟨⟨Discrete.functor fun i ↦ .of R (S i),
      Discrete.natTrans fun i ↦ CommAlgCat.ofHom (Pi.evalAlgHom _ _ _), ?_⟩, ?_⟩
  · exact CommAlgCat.isLimitPiFan fun i ↦ .of R (S i)
  · intro j
    dsimp
    rw [← iff_ind_isLocalIso]
    infer_instance

/-- The product of two ind-Zariski algebras is ind-Zariski. -/
instance prod [Algebra.IndZariski R S] [Algebra.IndZariski R T] :
    Algebra.IndZariski R (S × T) := by
  let F : ULift.{u} (Fin 2) → Type u := fun | ⟨0⟩ => S | ⟨1⟩ => T
  let : ∀ i, CommRing (F i) := fun | ⟨0⟩ => ‹_› | ⟨1⟩ => ‹_›
  let : ∀ i, Algebra R (F i) := fun | ⟨0⟩ => ‹_› | ⟨1⟩ => ‹_›
  have : ∀ i, IndZariski R (F i) := fun | ⟨0⟩ => ‹_› | ⟨1⟩ => ‹_›
  have := pi R F
  let e : (∀ i, F i) ≃ₐ[R] S × T :=
    { toFun := fun f ↦ (f ⟨0⟩, f ⟨1⟩)
      invFun := fun p ↦ fun | ⟨0⟩ => p.1 | ⟨1⟩ => p.2
      left_inv := fun f ↦ by ext ⟨i⟩; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Algebra.IndZariski.of_equiv (R := R) (S := ∀ i, F i) (T := S × T) e

instance function {ι : Type u} [_root_.Finite ι] (S : Type u) [CommRing S]
    [Algebra R S] [Algebra.IndZariski R S] : Algebra.IndZariski R (ι → S) :=
  pi R (fun _ ↦ S)

variable {R}

instance (priority := 100) of_isLocalIso [Algebra.IsLocalIso R S] : Algebra.IndZariski R S := by
  rw [iff_ind_isLocalIso]
  exact ObjectProperty.le_ind _ _ ‹_›

instance refl : Algebra.IndZariski R R :=
  Algebra.IndZariski.of_isLocalIso _

/-- The index category for the colimit presentation `M⁻¹R = colim_{m ∈ M} R[1/m]`:
a wrapper around the submonoid `M`, equipped with the divisibility preorder. -/
@[ext]
structure AwayIndex {R : Type u} [CommRing R] (M : Submonoid R) where
  /-- The underlying element of the submonoid. -/
  val : R
  /-- The element belongs to `M`. -/
  property : val ∈ M

namespace AwayIndex

variable {R : Type u} [CommRing R] {M : Submonoid R}

instance : Preorder (AwayIndex M) where
  le m m' := m.val ∣ m'.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

instance : IsDirected (AwayIndex M) (· ≤ ·) :=
  ⟨fun m m' ↦ ⟨⟨m.val * m'.val, M.mul_mem m.property m'.property⟩,
    ⟨m'.val, rfl⟩, ⟨m.val, mul_comm _ _⟩⟩⟩

instance : Nonempty (AwayIndex M) := ⟨⟨1, M.one_mem⟩⟩

end AwayIndex

/-- The transition map `Localization.Away m → Localization.Away m'` when `m ∣ m'`,
viewed as an `R`-algebra homomorphism. -/
noncomputable def awayDvdHom (R : Type u) [CommRing R] {m m' : R} (h : m ∣ m')
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalization.Away m A] [IsLocalization.Away m' B] : A →ₐ[R] B where
  __ := IsLocalization.Away.lift (S := A) m
    (g := algebraMap R B) (IsLocalization.Away.isUnit_of_dvd m' h)
  commutes' _ := IsLocalization.Away.lift_eq _ _ _

/-- The diagram `m ↦ Localization.Away m` indexed by elements of a submonoid `M ⊆ R`. -/
noncomputable def awayDiag (R : Type u) [CommRing R] (M : Submonoid R) :
    AwayIndex M ⥤ CommAlgCat.{u} R where
  obj m := .of R (Localization.Away m.val)
  map {m m'} h := CommAlgCat.ofHom (awayDvdHom R (m := m.val) (m' := m'.val) h.le)
  map_id m := by
    refine CommAlgCat.hom_ext (AlgHom.toRingHom_injective ?_)
    refine IsLocalization.ringHom_ext (.powers m.val) ?_
    ext _
    simp [awayDvdHom, IsLocalization.Away.lift]
  map_comp {m _ _} _ _ := by
    refine CommAlgCat.hom_ext (AlgHom.toRingHom_injective ?_)
    refine IsLocalization.ringHom_ext (.powers m.val) ?_
    ext _
    simp [awayDvdHom, IsLocalization.Away.lift]

instance (R : Type u) [CommRing R] (M : Submonoid R) (m : AwayIndex M) :
    IsLocalization.Away m.val ((awayDiag R M).obj m : Type u) :=
  inferInstanceAs (IsLocalization.Away m.val (Localization.Away m.val))

instance (R : Type u) [CommRing R] (M : Submonoid R) (m : AwayIndex M) :
    Algebra.IsLocalIso R ((awayDiag R M).obj m : Type u) :=
  inferInstanceAs (Algebra.IsLocalIso R (Localization.Away m.val))

/-- The `R`-algebra homomorphism `Localization.Away m → S` induced by the universal property,
where `S` is a localization of `R` at a submonoid `M` containing `m`. -/
noncomputable def awayToLocalization (R : Type u) [CommRing R] (M : Submonoid R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] (m : AwayIndex M) :
    Localization.Away m.val →ₐ[R] S where
  __ := IsLocalization.Away.lift (S := Localization.Away m.val) m.val
    (g := algebraMap R S) (IsLocalization.map_units S ⟨m.val, m.property⟩)
  commutes' _ := IsLocalization.Away.lift_eq _ _ _

/-- The cocone over `awayDiag R M` with apex `S` given by the maps `awayToLocalization`. -/
noncomputable def awayCocone (R : Type u) [CommRing R] (M : Submonoid R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] :
    awayDiag R M ⟶ (Functor.const (AwayIndex M)).obj (CommAlgCat.of R S) where
  app m := CommAlgCat.ofHom (awayToLocalization R M S m)
  naturality {m m'} _ := by
    refine CommAlgCat.hom_ext ?_
    have : Subsingleton (((awayDiag R M).obj m : Type u) →ₐ[R]
        (((Functor.const (AwayIndex M)).obj (CommAlgCat.of R S)).obj m' : Type u)) :=
      IsLocalization.algHom_subsingleton (.powers m.val)
    exact Subsingleton.elim _ _

/-- A localization of `R` at a submonoid `M` is the filtered colimit of `R[1/m]`
over `m ∈ M`, in the category of `R`-algebras. -/
noncomputable def awayColimitPresentation (R : Type u) [CommRing R] (M : Submonoid R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] :
    ColimitPresentation (AwayIndex M) (CommAlgCat.of R S) where
  diag := awayDiag R M
  ι := awayCocone R M S
  isColimit :=
    { desc c := CommAlgCat.ofHom <| IsLocalization.liftAlgHom (M := M)
        (f := Algebra.ofId R c.pt) fun y ↦ by
          have key : (c.ι.app ⟨y.val, y.property⟩).hom
              (algebraMap R (Localization.Away y.val) y.val) = algebraMap R c.pt y.val :=
            (c.ι.app ⟨y.val, y.property⟩).hom.commutes y.val
          rw [Algebra.ofId_apply, ← key]
          exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y.val) y.val).map
            (c.ι.app ⟨y.val, y.property⟩).hom
      fac c m := by
        refine CommAlgCat.hom_ext ?_
        have : Subsingleton (((awayDiag R M).obj m : Type u) →ₐ[R] (c.pt : Type u)) :=
          IsLocalization.algHom_subsingleton (.powers m.val)
        exact Subsingleton.elim _ _
      uniq c _ _ := by
        refine CommAlgCat.hom_ext ?_
        have : Subsingleton (S →ₐ[R] (c.pt : Type u)) :=
          IsLocalization.algHom_subsingleton M
        exact Subsingleton.elim _ _ }

lemma of_isLocalization (M : Submonoid R) [IsLocalization M S] : Algebra.IndZariski R S := by
  rw [iff_ind_isLocalIso]
  exact ⟨AwayIndex M, inferInstance, inferInstance, awayColimitPresentation R M S,
    fun m ↦ inferInstanceAs (Algebra.IsLocalIso R (Localization.Away m.val))⟩

instance localization (M : Submonoid R) : Algebra.IndZariski R (Localization M) :=
  of_isLocalization _ M

variable (R)

instance (priority := 100) _root_.Module.Flat.of_indZariski [Algebra.IndZariski R S] :
    Module.Flat R S := by
  rw [Module.Flat.iff_ind_flat]
  obtain ⟨J, _, _, pres, h⟩ := (Algebra.IndZariski.iff_ind_isLocalIso R S).mp ‹_›
  refine ⟨J, inferInstance, inferInstance, pres, fun i ↦ ?_⟩
  rw [CommAlgCat.flat_iff]
  exact @Algebra.IsLocalIso.flat _ _ _ _ _ (h i)

@[stacks 096T]
theorem bijectiveOnStalks_algebraMap [Algebra.IndZariski R S] :
    (algebraMap R S).BijectiveOnStalks := by
  obtain ⟨ι, _, _, P, h⟩ := IndZariski.exists_colimitPresentation (R := R) (S := S)
  exact RingHom.bijectiveOnStalks_algebraMap.mpr
    (Algebra.BijectiveOnStalks.of_colimitPresentation P fun i ↦
      RingHom.bijectiveOnStalks_algebraMap.mp
        (RingHom.IsLocalIso.bijectiveOnStalks (RingHom.isLocalIso_algebraMap.mpr (h i))))

instance (priority := 100) bijectiveOnStalks [Algebra.IndZariski R S] :
    Algebra.BijectiveOnStalks R S :=
  RingHom.bijectiveOnStalks_algebraMap.mp (bijectiveOnStalks_algebraMap R S)

/-- If `S` is a filtered colimit of ind-Zariski `R`-algebras, then `S` is ind-Zariski. -/
theorem of_colimitPresentation {ι : Type u} [SmallCategory ι] [IsFiltered ι]
    (P : ColimitPresentation ι (CommAlgCat.of R S))
    (h : ∀ (i : ι), Algebra.IndZariski R (P.diag.obj i)) : Algebra.IndZariski R S := by
  rw [iff_ind_isLocalIso,
    ← ObjectProperty.ind_ind (CommAlgCat.isLocalIso_le_isFinitelyPresentable R)]
  exact ⟨ι, ‹_›, ‹_›, P, fun i ↦ (iff_ind_isLocalIso R _).mp (h i)⟩

end Algebra.IndZariski

end Algebra

section RingHom

/-- A ring hom is ind-Zariski if and only if it is an ind-Zariski algebra. -/
@[stacks 096N, algebraize Algebra.IndZariski]
def RingHom.IndZariski {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.IndZariski R S

namespace RingHom.IndZariski

lemma algebraMap_iff [Algebra R S] :
    (algebraMap R S).IndZariski ↔ Algebra.IndZariski R S :=
  toAlgebra_algebraMap (R := R) (S := S).symm ▸ Iff.rfl

variable {R S T}

lemma iff_ind_isLocalIso (f : R →+* S) :
    f.IndZariski ↔ MorphismProperty.ind.{u}
      (RingHom.toMorphismProperty RingHom.IsLocalIso) (CommRingCat.ofHom f) := by
  algebraize [f]
  rw [RingHom.IndZariski, Algebra.IndZariski.iff_ind_isLocalIso, ← f.algebraMap_toAlgebra,
    RingHom.IsLocalIso.respectsIso.ind_toMorphismProperty_iff_ind_toObjectProperty,
    CommAlgCat.isLocalIso_eq]

/-- A ring hom is ind-Zariski if and only if it can be written
as a colimit of local isomorphisms. -/
lemma iff_exists {R S : CommRingCat.{u}} (f : R ⟶ S) :
    f.hom.IndZariski ↔
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ CommRingCat.{u})
      (t : (Functor.const J).obj R ⟶ D) (c : D ⟶ (Functor.const J).obj S)
      (_ : IsColimit (.mk _ c)), ∀ i, (t.app i).hom.IsLocalIso ∧ t.app i ≫ c.app i = f :=
  RingHom.IndZariski.iff_ind_isLocalIso _

lemma id : (RingHom.id R).IndZariski :=
  Algebra.IndZariski.refl

/-- Local isomorphisms are finitely presentable morphisms in `CommRingCat`. -/
lemma _root_.CommRingCat.isLocalIso_le_isFinitelyPresentable :
    RingHom.toMorphismProperty RingHom.IsLocalIso ≤
      MorphismProperty.isFinitelyPresentable.{u} CommRingCat.{u} := by
  intro X Y f hf
  apply CommRingCat.isFinitelyPresentable_hom
  have hf' : f.hom.IsLocalIso := hf
  algebraize [f.hom]
  have hloc : Algebra.IsLocalIso X Y := hf'
  have := Algebra.IsLocalIso.finitePresentation X Y
  rw [← f.hom.algebraMap_toAlgebra]
  exact RingHom.finitePresentation_algebraMap.mpr ‹_›

/-- Ind-Zariski is equivalent to ind-ind-Zariski. -/
lemma iff_ind_indZariski (f : R →+* S) :
    f.IndZariski ↔ MorphismProperty.ind.{u}
      (RingHom.toMorphismProperty RingHom.IndZariski) (CommRingCat.ofHom f) := by
  rw [iff_ind_isLocalIso]
  have heq : RingHom.toMorphismProperty RingHom.IndZariski =
      MorphismProperty.ind.{u} (RingHom.toMorphismProperty RingHom.IsLocalIso) := by
    ext X Y g
    exact iff_ind_isLocalIso g.hom
  rw [heq, MorphismProperty.ind_ind CommRingCat.isLocalIso_le_isFinitelyPresentable.{u}]

lemma respectsIso :
    RingHom.RespectsIso
      (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) ↦ f.IndZariski) := by
  rw [RingHom.toMorphismProperty_respectsIso_iff]
  have heq : RingHom.toMorphismProperty
      (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) ↦ f.IndZariski) =
      MorphismProperty.ind.{u} (RingHom.toMorphismProperty RingHom.IsLocalIso) := by
    ext X Y g
    exact iff_ind_isLocalIso g.hom
  rw [heq]
  have : (RingHom.toMorphismProperty RingHom.IsLocalIso).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.IsLocalIso.respectsIso
  infer_instance

section PreIndSpreads

private lemma isPushout_localizationAway {B C : CommRingCat.{u}} (φ : B ⟶ C)
    (b : B) (c : C) (h : φ.hom b = c) :
    ∃ fₘ, IsPushout φ
      (CommRingCat.ofHom (algebraMap B (Localization.Away b)))
      (CommRingCat.ofHom (algebraMap C (Localization.Away c))) fₘ := by
  have hg : IsUnit (((algebraMap C (Localization.Away c)).comp φ.hom) b) := by
    rw [RingHom.comp_apply, h]; exact IsLocalization.Away.algebraMap_isUnit c
  let fₘ : CommRingCat.of (Localization.Away b) ⟶ CommRingCat.of (Localization.Away c) :=
    CommRingCat.ofHom <| IsLocalization.Away.lift b
      (g := (algebraMap C (Localization.Away c)).comp φ.hom) hg
  have hfₘ (x : B) : fₘ.hom (algebraMap B (Localization.Away b) x) =
      algebraMap C (Localization.Away c) (φ.hom x) :=
    IsLocalization.Away.lift_eq b hg x
  have hw : φ ≫ CommRingCat.ofHom (algebraMap C (Localization.Away c)) =
      CommRingCat.ofHom (algebraMap B (Localization.Away b)) ≫ fₘ := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, hfₘ]
  refine ⟨fₘ, IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw (fun s ↦
    CommRingCat.ofHom <| IsLocalization.Away.lift c (g := s.inl.hom) (by
      have hc : s.inl.hom c = s.inr.hom (algebraMap B (Localization.Away b) b) := by
        rw [← h]
        exact congrArg (fun m ↦ m.hom b) s.condition
      rw [hc]
      exact (IsLocalization.Away.algebraMap_isUnit b).map s.inr.hom))
    (fun s ↦ by
      apply CommRingCat.hom_ext
      refine RingHom.ext fun x ↦ ?_
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      exact IsLocalization.Away.lift_eq c _ x)
    (fun s ↦ by
      apply CommRingCat.hom_ext
      refine IsLocalization.ringHom_ext (Submonoid.powers b) (RingHom.ext fun x ↦ ?_)
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, hfₘ]
      rw [IsLocalization.Away.lift_eq c]
      exact congrArg (fun m ↦ m.hom x) s.condition)
    (fun s m hml _ ↦ by
      apply CommRingCat.hom_ext
      refine IsLocalization.ringHom_ext (Submonoid.powers c) (RingHom.ext fun x ↦ ?_)
      simp only [CommRingCat.hom_ofHom, RingHom.comp_apply]
      rw [IsLocalization.Away.lift_eq c]
      exact congrArg (fun k ↦ k.hom x) hml))⟩

private lemma iso_of_pushout_factor {X₀ X₁ X₂ U₀ V₀ U₂ V₂ : CommRingCat.{u}}
    {α : X₀ ⟶ X₁} {β : X₁ ⟶ X₂} {u : X₀ ⟶ U₀} {v : X₀ ⟶ V₀}
    {pU : X₂ ⟶ U₂} {qU : U₀ ⟶ U₂} {pV : X₂ ⟶ V₂} {qV : V₀ ⟶ V₂}
    (hU : IsPushout (α ≫ β) u pU qU) (hV : IsPushout (α ≫ β) v pV qV)
    (e : pushout α u ≅ pushout α v) (he : pushout.inl α u ≫ e.hom = pushout.inl α v) :
    ∃ ef : U₂ ≅ V₂, pU ≫ ef.hom = pV := by
  have hU_step := IsPushout.of_left' hU (IsPushout.of_hasPushout α u)
  obtain ⟨inr_v, hV_raw⟩ : ∃ inr_v, IsPushout β (pushout.inl α v) pV inr_v :=
    ⟨_, IsPushout.of_left' hV (IsPushout.of_hasPushout α v)⟩
  have hV_step : IsPushout β (pushout.inl α u) pV (e.hom ≫ inr_v) :=
    IsPushout.of_iso' hV_raw (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simpa using he.symm) (by simp) (by simp)
  exact ⟨hU_step.isoIsPushout _ _ hV_step, hU_step.inl_isoIsPushout_hom _ _ hV_step⟩

/-- Local isomorphisms pre-ind-spread along filtered colimits of commutative rings. -/
instance _root_.CommRingCat.preIndSpreads_isLocalIso :
    MorphismProperty.PreIndSpreads.{u}
      (RingHom.toMorphismProperty RingHom.IsLocalIso : MorphismProperty CommRingCat.{u}) where
  exists_isPushout {J} _ _ D c hc A g hg := by
    classical
    have htE : CommRingCat.etale g := by
      change g.hom.Etale
      algebraize [g.hom]
      have h1 : Algebra.IsLocalIso c.pt A := hg
      have h2 := Algebra.IsLocalIso.etale c.pt A
      rw [← g.hom.algebraMap_toAlgebra]
      exact RingHom.etale_algebraMap.mpr h2
    obtain ⟨j₀, A₀, f₀, v₀, hpo, hf₀⟩ :=
      CommRingCat.etale.exists_isPushout_of_isFiltered hc g htE
    let DA : CategoryTheory.Under j₀ ⥤ CommRingCat.{u} :=
      (CategoryTheory.Under.post D ⋙ CategoryTheory.Under.pushout f₀) ⋙
        CategoryTheory.Under.forget _
    let cA₀ : Cocone DA :=
      (CategoryTheory.Under.pushout f₀ ⋙ CategoryTheory.Under.forget _).mapCocone
        (c.underPost j₀)
    let cA : Cocone DA := cA₀.extend hpo.isoPushout.inv
    let hcA : IsColimit cA := IsColimit.extendIso _ (isColimitOfPreserves _ (hc.underPost j₀))
    have hcA_inl (k : CategoryTheory.Under j₀) :
        pushout.inl (D.map k.hom) f₀ ≫ cA.ι.app k = c.ι.app k.right ≫ g := by
      simp [cA, cA₀]
    have hcA_inr (k : CategoryTheory.Under j₀) :
        pushout.inr (D.map k.hom) f₀ ≫ cA.ι.app k = v₀ := by
      simp [cA, cA₀]
    have hpo_stage (k : CategoryTheory.Under j₀) :
        IsPushout (c.ι.app k.right) (pushout.inl (D.map k.hom) f₀) g (cA.ι.app k) :=
      IsPushout.of_left (by rwa [c.w, hcA_inr]) (hcA_inl k).symm (IsPushout.of_hasPushout _ _)
    have hpo_step {k l : CategoryTheory.Under j₀} (φ : k ⟶ l) :
        IsPushout (D.map φ.right) (pushout.inl (D.map k.hom) f₀)
          (pushout.inl (D.map l.hom) f₀) (DA.map φ) := by
      have h1 : IsPushout (D.map k.hom ≫ D.map φ.right) f₀ (pushout.inl (D.map l.hom) f₀)
          (pushout.inr (D.map k.hom) f₀ ≫ DA.map φ) := by
        have hcomp : D.map k.hom ≫ D.map φ.right = D.map l.hom := by
          rw [← D.map_comp, CategoryTheory.Under.w]
        have hinr : pushout.inr (D.map k.hom) f₀ ≫ DA.map φ = pushout.inr (D.map l.hom) f₀ := by
          simp [DA, CategoryTheory.Under.post, CategoryTheory.Under.pushout]
        rw [hcomp, hinr]
        exact IsPushout.of_hasPushout _ _
      exact IsPushout.of_left h1 (by simp [DA, CategoryTheory.Under.post,
        CategoryTheory.Under.pushout]) (IsPushout.of_hasPushout _ _)
    algebraize [g.hom]
    have hLI : Algebra.IsLocalIso c.pt A := hg
    have h1_mem : (1 : A) ∈ Ideal.span
        {a : A | Algebra.IsStandardOpenImmersion c.pt (Localization.Away a)} := by
      rw [Algebra.IsLocalIso.span_isStandardOpenImmersion_eq_top]
      trivial
    rw [Submodule.mem_span_set] at h1_mem
    obtain ⟨coeff, hsupp, hsum⟩ := h1_mem
    let s : Finset A := coeff.support
    have hs_std : ∀ a ∈ s, Algebra.IsStandardOpenImmersion c.pt (Localization.Away a) :=
      fun a ha ↦ hsupp ha
    have hr_ex : ∀ a : s, ∃ r : c.pt, IsLocalization.Away r (Localization.Away a.val) :=
      fun a ↦ (hs_std a.val a.property).exists_away
    choose r hr using hr_ex
    -- Lift `r a`, `a`, and `coeff a` for all `a : s` to a single stage `k₁ : Under j₀`.
    have hr_lift : ∀ a : s, ∃ (k : CategoryTheory.Under j₀) (x : D.obj k.right),
        (c.ι.app k.right).hom x = r a := fun a ↦ by
      obtain ⟨j, x, hx⟩ := Concrete.isColimit_exists_rep _ hc (r a)
      let k : CategoryTheory.Under j₀ := CategoryTheory.Under.mk (IsFiltered.leftToMax j₀ j)
      refine ⟨k, (D.map (IsFiltered.rightToMax j₀ j)).hom x, ?_⟩
      change (D.map (IsFiltered.rightToMax j₀ j) ≫ c.ι.app (IsFiltered.max j₀ j)).hom x = r a
      rw [c.w]
      exact hx
    choose kr xr hxr using hr_lift
    have ha_lift : ∀ a : s, ∃ (k : CategoryTheory.Under j₀) (x : DA.obj k),
        (cA.ι.app k).hom x = a.val := fun a ↦ Concrete.isColimit_exists_rep _ hcA a.val
    choose ka xa hxa using ha_lift
    have hc_lift : ∀ a : s, ∃ (k : CategoryTheory.Under j₀) (x : DA.obj k),
        (cA.ι.app k).hom x = coeff a.val :=
      fun a ↦ Concrete.isColimit_exists_rep _ hcA (coeff a.val)
    choose kc xc hxc using hc_lift
    let O₁ : Finset (CategoryTheory.Under j₀) :=
      (Finset.univ.image kr) ∪ (Finset.univ.image ka) ∪ (Finset.univ.image kc)
    let k₁ : CategoryTheory.Under j₀ := IsFiltered.sup O₁ ∅
    let r₁ (a : s) : D.obj k₁.right :=
      (D.map (IsFiltered.toSup O₁ ∅ (by simp [O₁] : kr a ∈ O₁)).right).hom (xr a)
    let a₁ (a : s) : DA.obj k₁ :=
      (DA.map (IsFiltered.toSup O₁ ∅ (by simp [O₁] : ka a ∈ O₁))).hom (xa a)
    let c₁ (a : s) : DA.obj k₁ :=
      (DA.map (IsFiltered.toSup O₁ ∅ (by simp [O₁] : kc a ∈ O₁))).hom (xc a)
    have hr₁ (a : s) : (c.ι.app k₁.right).hom (r₁ a) = r a := by
      change (D.map _ ≫ c.ι.app k₁.right).hom (xr a) = r a
      rw [c.w]
      exact hxr a
    have ha₁ (a : s) : (cA.ι.app k₁).hom (a₁ a) = a.val := by
      change (DA.map _ ≫ cA.ι.app k₁).hom (xa a) = a.val
      rw [cA.w]
      exact hxa a
    have hc₁ (a : s) : (cA.ι.app k₁).hom (c₁ a) = coeff a.val := by
      change (DA.map _ ≫ cA.ι.app k₁).hom (xc a) = coeff a.val
      rw [cA.w]
      exact hxc a
    -- Advance to `k₂` so that `∑ c₂ a * a₂ a = 1`.
    have hsum_eq : (cA.ι.app k₁).hom (∑ a : s, c₁ a * a₁ a) = (cA.ι.app k₁).hom 1 := by
      rw [map_sum, map_one]
      simp only [map_mul, hc₁, ha₁]
      change ∑ a ∈ s.attach, coeff a.val * a.val = 1
      rw [Finset.sum_attach s (fun a ↦ coeff a * a)]
      simpa [s, Finsupp.sum, smul_eq_mul] using hsum
    obtain ⟨k₂, w₁₂, hw₁₂⟩ := (IsColimit.eq_iff' hcA _ _).mp hsum_eq
    let r₂ (a : s) : D.obj k₂.right := (D.map w₁₂.right).hom (r₁ a)
    let a₂ (a : s) : DA.obj k₂ := (DA.map w₁₂).hom (a₁ a)
    let c₂ (a : s) : DA.obj k₂ := (DA.map w₁₂).hom (c₁ a)
    have hr₂ (a : s) : (c.ι.app k₂.right).hom (r₂ a) = r a := by
      change (D.map w₁₂.right ≫ c.ι.app k₂.right).hom (r₁ a) = r a
      rw [c.w]
      exact hr₁ a
    have ha₂ (a : s) : (cA.ι.app k₂).hom (a₂ a) = a.val := by
      change (DA.map w₁₂ ≫ cA.ι.app k₂).hom (a₁ a) = a.val
      rw [cA.w]
      exact ha₁ a
    have hsum₂ : ∑ a : s, c₂ a * a₂ a = 1 := by
      have h : (DA.map w₁₂).hom (∑ a : s, c₁ a * a₁ a) = (DA.map w₁₂).hom 1 := hw₁₂
      simpa only [map_sum, map_mul, map_one, c₂, a₂] using h
    -- For each `a : s`, spread `Localization.Away (r a) ≃ Localization.Away a` down to a
    -- finite stage `l a : Under k₂.right` via `exists_iso_pushout_of_isFinitelyPresentable`.
    let f₂ : D.obj k₂.right ⟶ DA.obj k₂ := pushout.inl (D.map k₂.hom) f₀
    have hf₂_fp : f₂.hom.FinitePresentation := by
      have hf₂E : CommRingCat.etale f₂ := CommRingCat.etale.pushout_inl _ _ hf₀
      change f₂.hom.Etale at hf₂E
      exact hf₂E.finitePresentation
    let u (a : s) : D.obj k₂.right ⟶ CommRingCat.of (Localization.Away (r₂ a)) :=
      CommRingCat.ofHom (algebraMap (D.obj k₂.right) (Localization.Away (r₂ a)))
    let v (a : s) : D.obj k₂.right ⟶ CommRingCat.of (Localization.Away (a₂ a)) :=
      f₂ ≫ CommRingCat.ofHom (algebraMap (DA.obj k₂) (Localization.Away (a₂ a)))
    have hspread : ∀ a : s, ∃ (l : CategoryTheory.Under k₂.right)
        (e' : pushout (D.map l.hom) (u a) ≅ pushout (D.map l.hom) (v a)),
        pushout.inl (D.map l.hom) (u a) ≫ e'.hom = pushout.inl (D.map l.hom) (v a) := fun a ↦ by
      have hu : MorphismProperty.isFinitelyPresentable.{u} CommRingCat.{u} (u a) := by
        apply CommRingCat.isFinitelyPresentable_hom
        rw [CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap]
        exact IsLocalization.Away.finitePresentation (r₂ a)
      have hv : MorphismProperty.isFinitelyPresentable.{u} CommRingCat.{u} (v a) := by
        apply CommRingCat.isFinitelyPresentable_hom
        rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
        exact RingHom.FinitePresentation.comp
          (RingHom.finitePresentation_algebraMap.mpr
            (IsLocalization.Away.finitePresentation (a₂ a)))
          hf₂_fp
      obtain ⟨_, hpo_u⟩ := isPushout_localizationAway (c.ι.app k₂.right) (r₂ a) (r a) (hr₂ a)
      obtain ⟨_, hpo_v_loc⟩ := isPushout_localizationAway (cA.ι.app k₂) (a₂ a) a.val (ha₂ a)
      have hpo_v := (hpo_stage k₂).paste_vert hpo_v_loc
      have : IsLocalization.Away (r a) (Localization.Away a.val) := hr a
      let e_alg : Localization.Away (r a) ≃ₐ[c.pt] Localization.Away a.val :=
        IsLocalization.algEquiv (Submonoid.powers (r a)) _ _
      let e : CommRingCat.of (Localization.Away (r a)) ≅
          CommRingCat.of (Localization.Away a.val) :=
        e_alg.toRingEquiv.toCommRingCatIso
      have he : CommRingCat.ofHom (algebraMap c.pt (Localization.Away (r a))) ≫ e.hom =
          g ≫ CommRingCat.ofHom (algebraMap A (Localization.Away a.val)) := by
        apply CommRingCat.hom_ext
        ext x
        change e_alg (algebraMap c.pt (Localization.Away (r a)) x) =
          algebraMap A (Localization.Away a.val) (g.hom x)
        rw [e_alg.commutes, IsScalarTower.algebraMap_apply c.pt A (Localization.Away a.val)]
        rfl
      exact MorphismProperty.exists_iso_pushout_of_isFinitelyPresentable hc hu hv hpo_u hpo_v e he
    choose la ea hea using hspread
    -- Take a common stage `l : Under k₂.right` above all `la a`.
    let Ol : Finset (CategoryTheory.Under k₂.right) := Finset.univ.image la
    let l : CategoryTheory.Under k₂.right := IsFiltered.sup Ol ∅
    let kf : CategoryTheory.Under j₀ := CategoryTheory.Under.mk (k₂.hom ≫ l.hom)
    let w₂f : k₂ ⟶ kf := CategoryTheory.Under.homMk l.hom rfl
    let ff : D.obj l.right ⟶ DA.obj kf := pushout.inl (D.map kf.hom) f₀
    refine ⟨l.right, DA.obj kf, ff, cA.ι.app kf, hpo_stage kf, ?_⟩
    change ff.hom.IsLocalIso
    algebraize [ff.hom]
    rw [← ff.hom.algebraMap_toAlgebra, RingHom.isLocalIso_algebraMap,
      Algebra.IsLocalIso.iff_span_isStandardOpenImmersion_eq_top, Ideal.eq_top_iff_one]
    have hsumf : ∑ a : s, (DA.map w₂f).hom (c₂ a) * (DA.map w₂f).hom (a₂ a) = 1 := by
      simpa only [map_sum, map_mul, map_one] using congrArg (DA.map w₂f).hom hsum₂
    rw [← hsumf]
    refine Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    -- Show `Localization.Away ((DA.map w₂f).hom (a₂ a))` is isomorphic to
    -- `Localization.Away ((D.map l.hom).hom (r₂ a))` as a `D.obj l.right`-algebra.
    let φ : la a ⟶ l := IsFiltered.toSup Ol ∅ (Finset.mem_image_of_mem la (Finset.mem_univ a))
    have hDl : D.map (la a).hom ≫ D.map φ.right = D.map l.hom := by
      rw [← D.map_comp, CategoryTheory.Under.w]
    let rf : D.obj l.right := (D.map l.hom).hom (r₂ a)
    let af : DA.obj kf := (DA.map w₂f).hom (a₂ a)
    obtain ⟨q_u, hpo_u⟩ := isPushout_localizationAway (D.map l.hom) (r₂ a) rf rfl
    obtain ⟨q_v, hpo_v_loc⟩ := isPushout_localizationAway (DA.map w₂f) (a₂ a) af rfl
    have hpo_v : IsPushout (D.map l.hom) (v a)
        (ff ≫ CommRingCat.ofHom (algebraMap (DA.obj kf) (Localization.Away af))) q_v :=
      (hpo_step w₂f).paste_vert hpo_v_loc
    have hpo_u' : IsPushout (D.map (la a).hom ≫ D.map φ.right) (u a)
        (CommRingCat.ofHom (algebraMap (D.obj l.right) (Localization.Away rf))) q_u := by
      rwa [hDl]
    have hpo_v' : IsPushout (D.map (la a).hom ≫ D.map φ.right) (v a)
        (ff ≫ CommRingCat.ofHom (algebraMap (DA.obj kf) (Localization.Away af))) q_v := by
      rwa [hDl]
    obtain ⟨ef, hef_inl⟩ := iso_of_pushout_factor hpo_u' hpo_v' (ea a) (hea a)
    let e_alg : Localization.Away rf ≃ₐ[D.obj l.right] Localization.Away af :=
      AlgEquiv.ofCommutes ef.commRingCatIsoToRingEquiv fun x ↦ by
        have h := congrArg (fun m ↦ m.hom x) hef_inl
        rw [IsScalarTower.algebraMap_apply (D.obj l.right) (DA.obj kf) (Localization.Away af)]
        exact h
    exact Algebra.IsStandardOpenImmersion.of_algEquiv e_alg

end PreIndSpreads

/-- The composition of an ind-Zariski ring homomorphism with a local isomorphism is
ind-Zariski. -/
theorem comp_isLocalIso {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
    {f : X →+* Y} {t : Y →+* Z} (ht : t.IsLocalIso) (hf : f.IndZariski) :
    (t.comp f).IndZariski := by
  rw [iff_ind_isLocalIso] at hf ⊢
  exact MorphismProperty.ind_comp_mem hf ht

variable {f : R →+* S} {g : S →+* T}

lemma comp (hg : g.IndZariski) (hf : f.IndZariski) : (g.comp f).IndZariski := by
  have : (MorphismProperty.ind.{u} (RingHom.toMorphismProperty
      RingHom.IsLocalIso : MorphismProperty CommRingCat.{u})).IsStableUnderComposition :=
    MorphismProperty.IsStableUnderComposition.ind_of_le_isFinitelyPresentable
      CommRingCat.isLocalIso_le_isFinitelyPresentable
  rw [iff_ind_isLocalIso] at hf hg ⊢
  exact (MorphismProperty.ind.{u} _).comp_mem (CommRingCat.ofHom f) (CommRingCat.ofHom g) hf hg

lemma prod {g : R →+* T} (hf : f.IndZariski) (hg : g.IndZariski) : (f.prod g).IndZariski := by
  algebraize [f, g]
  exact Algebra.IndZariski.prod R S T

lemma pi {ι : Type u} [_root_.Finite ι] (S : ι → Type u) [∀ i, CommRing (S i)]
    (f : ∀ i, R →+* (S i)) (hf : ∀ i, (f i).IndZariski) : (RingHom.pi f).IndZariski := by
  let (i : ι) : Algebra R (S i) := (f i).toAlgebra
  have (i : ι) : Algebra.IndZariski R (S i) := hf i
  exact Algebra.IndZariski.pi R S

lemma flat (h : f.IndZariski) : f.Flat := by
  algebraize [f]
  exact .of_indZariski R S

@[stacks 096T]
theorem bijectiveOnStalks (h : f.IndZariski) : f.BijectiveOnStalks := by
  algebraize [f]
  exact Algebra.IndZariski.bijectiveOnStalks_algebraMap R S

/-- A ring hom is ind-Zariski if it can be written as a filtered colimit of ind-Zariski maps. -/
lemma of_isColimit {R S : CommRingCat.{u}} (f : R ⟶ S) (J : Type u) [SmallCategory J]
    [IsFiltered J] (D : J ⥤ CommRingCat.{u}) {t : (Functor.const J).obj R ⟶ D}
    {c : D ⟶ (Functor.const J).obj S} (hc : IsColimit (.mk _ c))
    (htc : ∀ i, (t.app i).hom.IndZariski ∧ t.app i ≫ c.app i = f) : f.hom.IndZariski := by
  refine (iff_ind_indZariski _).mpr ⟨J, ‹_›, ‹_›, D, t, c, hc, fun j ↦ ?_⟩
  exact htc j

theorem _root_.Algebra.IndZariski.iff_ind_indZariski [Algebra R S] :
    Algebra.IndZariski R S ↔ ObjectProperty.ind.{u}
      (RingHom.toObjectProperty RingHom.IndZariski R) (.of R S) :=
  (algebraMap_iff (R := R) (S := S)).symm.trans
    ((RingHom.IndZariski.iff_ind_indZariski _).trans
      respectsIso.ind_toMorphismProperty_iff_ind_toObjectProperty)

end RingHom.IndZariski

namespace Algebra.IndZariski

@[stacks 096Q]
lemma trans [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.IndZariski R S] [Algebra.IndZariski S T] :
    Algebra.IndZariski R T := by
  rw [← RingHom.IndZariski.algebraMap_iff R T, IsScalarTower.algebraMap_eq R S T]
  exact RingHom.IndZariski.comp
    ((RingHom.IndZariski.algebraMap_iff S T).mpr ‹_›)
    ((RingHom.IndZariski.algebraMap_iff R S).mpr ‹_›)

end Algebra.IndZariski

end RingHom
