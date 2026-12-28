/-
Copyright (c) 2025 Jiedong Jiang, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang, Christian Merten
-/
import Proetale.Algebra.WContractibleCover
import Proetale.Topology.SpectralSpace.WLocal.Pullback
import Proetale.Algebra.HenselianLocalRing
import Proetale.Algebra.IndEtale
import Proetale.Algebra.IndWeaklyEtale
import Proetale.Algebra.IndZariski
import Proetale.Algebra.PullbackProfinite
import Mathlib.Topology.Category.Stonean.Basic
import Proetale.Mathlib.Topology.Connected.TotallyDisconnected
import Proetale.Mathlib.RingTheory.Spectrum.Prime.Topology
import Proetale.Mathlib.Topology.Constructions

/-!
# w-contractible rings

A ring is w-contractible if it is w-strictly-local and the space of connected components of
its prime spectrum is extremally disconnected.

Every w-contractible ring is indeed contractible in the ind-étale topology in the following
sense: If `R` is w-contractible, then every ind-étale faithfully flat map `R →+* S`
has a retraction.

The ind-étale site has enough contractible objects, in the sense that every ring admits a
faithfully flat, ind-étale algebra that is w-contractible.
-/

universe u

/-- A ring `R` is w-contractible if it is w-strictly-local and the space of connected components
of `Spec R` is extremally disconnected. -/
class IsWContractibleRing (R : Type*) [CommRing R] extends IsWStrictlyLocalRing R where
  extremallyDisconnected_connectedComponents :
    ExtremallyDisconnected (ConnectedComponents <| PrimeSpectrum R)

open PrimeSpectrum TopologicalSpace
open scoped TensorProduct

noncomputable section

namespace WContractification

variable {A : Type u} [CommRing A]

/-!
## The W-Contractification

In this section, we construct w-contractification of w-strictly local rings.
-/

def RestrictClopen (W : Clopens (PrimeSpectrum A)) : Type u :=
  Localization.Away (isIdempotentElemEquivClopens.symm W).val

namespace RestrictClopen

variable {W W₁ W₂ : Clopens (PrimeSpectrum A)}

instance commRing : CommRing (RestrictClopen W) := fast_instance%
  inferInstanceAs <| CommRing <| Localization.Away _

instance algebra : Algebra A (RestrictClopen W) := fast_instance%
  inferInstanceAs <| Algebra A <| Localization.Away _

instance away : IsLocalization.Away (isIdempotentElemEquivClopens.symm W).val
    (RestrictClopen W) :=
  inferInstanceAs <| IsLocalization.Away (isIdempotentElemEquivClopens.symm W).val <|
    Localization.Away (isIdempotentElemEquivClopens.symm W).val

instance isStandardOpenImmersion : Algebra.IsStandardOpenImmersion A (RestrictClopen W) :=
  ⟨(isIdempotentElemEquivClopens.symm W).val, RestrictClopen.away⟩

lemma val_dvd {W₁ W₂ : Clopens (PrimeSpectrum A)} (h : W₁ ≤ W₂) :
    (isIdempotentElemEquivClopens.symm W₂).val ∣
    (isIdempotentElemEquivClopens.symm W₁).val := by
  use (isIdempotentElemEquivClopens.symm W₁).val
  nth_rw 1 [(isIdempotentElemEquivClopens.symm.monotone h).symm, mul_comm]

open IsLocalization Away in
def map {W₁ W₂ : Clopens (PrimeSpectrum A)} (h : W₁ ≤ W₂) :
    RestrictClopen W₂ →ₐ[A] RestrictClopen W₁ where
  toRingHom := lift (isIdempotentElemEquivClopens.symm W₂).val (isUnit_of_dvd _ (val_dvd h))
  commutes' r := by simp

/-- The range of `Spec`-side comap of the algebra map `A → RestrictClopen W` is `W`. -/
lemma range_comap (W : Clopens (PrimeSpectrum A)) :
    Set.range (PrimeSpectrum.comap (algebraMap A (RestrictClopen W))) =
      (W : Set (PrimeSpectrum A)) := by
  rw [localization_away_comap_range (RestrictClopen W) (isIdempotentElemEquivClopens.symm W).val]
  exact congr_arg Opens.carrier (basicOpen_isIdempotentElemEquivClopens_symm W)

end RestrictClopen

open scoped CategoryTheory
open CategoryTheory.Limits Topology PrimeSpectrum ConnectedComponents Continuous

section Restriction
variable (T : Set (ConnectedComponents (PrimeSpectrum A)))

def Restriction.diag :
    {W : Clopens (PrimeSpectrum A) // ConnectedComponents.mk ⁻¹' T ≤ W}ᵒᵖ ⥤ CommAlgCat A where
  obj W := .of A (RestrictClopen W.unop.val)
  map {X Y} f := CommAlgCat.ofHom (RestrictClopen.map f.unop.le)
  map_id X := by
    apply CommAlgCat.hom_ext
    exact Subsingleton.elim
      (h := IsLocalization.algHom_subsingleton
        (Submonoid.powers (isIdempotentElemEquivClopens.symm X.unop.val).val)) _ _
  map_comp {X _ _} _ _ := by
    apply CommAlgCat.hom_ext
    exact Subsingleton.elim
      (h := IsLocalization.algHom_subsingleton
        (Submonoid.powers (isIdempotentElemEquivClopens.symm X.unop.val).val)) _ _

def Restriction : Type u :=
  colimit (C := CommAlgCat A) (Restriction.diag T)

namespace Restriction

instance commRing : CommRing (Restriction T) :=
  inferInstanceAs <| CommRing <| colimit (C := CommAlgCat A) (Restriction.diag T)

instance algebra : Algebra A (Restriction T) :=
  inferInstanceAs <| Algebra A <| colimit (C := CommAlgCat A) (Restriction.diag T)

instance nonempty_index :
    Nonempty {W : Clopens (PrimeSpectrum A) // ConnectedComponents.mk ⁻¹' T ≤ W} :=
  ⟨⟨⊤, le_top⟩⟩

instance isCofiltered_index : CategoryTheory.IsCofiltered
    {W : Clopens (PrimeSpectrum A) // ConnectedComponents.mk ⁻¹' T ≤ W} where
  cone_objs := fun ⟨W₁, h₁⟩ ⟨W₂, h₂⟩ =>
    ⟨⟨W₁ ⊓ W₂, le_inf h₁ h₂⟩, CategoryTheory.homOfLE (Subtype.mk_le_mk.mpr inf_le_left),
      CategoryTheory.homOfLE (Subtype.mk_le_mk.mpr inf_le_right), trivial⟩
  cone_maps := fun X _ _ _ => ⟨X, CategoryTheory.CategoryStruct.id X, Subsingleton.elim _ _⟩

instance indZariski : Algebra.IndZariski A (Restriction T) := by
  rw [Algebra.IndZariski.iff_ind_isLocalIso]
  exact ⟨_, inferInstance, inferInstance, .colimit (Restriction.diag T),
    fun W => show Algebra.IsLocalIso A (RestrictClopen W.unop.val) from inferInstance⟩

lemma algebraMap_surjective : Function.Surjective (algebraMap A (Restriction T)) := by
  intro x
  -- The forgetful functor preserves filtered colimits, giving joint surjectivity.
  have hc := CategoryTheory.Limits.colimit.isColimit (Restriction.diag T)
  have hc' := CategoryTheory.Limits.isColimitOfPreserves
    (CategoryTheory.forget (CommAlgCat A)) hc
  obtain ⟨⟨j⟩, y, hy⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit hc' x
  -- `algebraMap A (RestrictClopen j.val)` is surjective (localization at an idempotent).
  have hpiece : Function.Surjective (algebraMap A (RestrictClopen j.val)) :=
    IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
      (isIdempotentElemEquivClopens.symm j.val).val
      (isIdempotentElemEquivClopens.symm j.val).prop
  obtain ⟨a, ha⟩ := hpiece y
  refine ⟨a, ?_⟩
  simp only [CategoryTheory.Functor.mapCocone_ι_app, colimit.cocone_ι] at hy
  rw [← hy, ← ha]
  exact ((colimit.ι (Restriction.diag T) (Opposite.op j)).hom.commutes a).symm

variable {T}

/-- The zero locus of the kernel of `A → RestrictClopen W` equals `W`. -/
lemma zeroLocus_ker_restrictClopen_eq (W : Clopens (PrimeSpectrum A)) :
    zeroLocus (RingHom.ker (algebraMap A (RestrictClopen W)) : Set A) =
      (W : Set (PrimeSpectrum A)) := by
  rw [← range_comap_of_surjective (RestrictClopen W) (algebraMap A (RestrictClopen W))
        (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem _
          (isIdempotentElemEquivClopens.symm W).prop),
      RestrictClopen.range_comap]

/-- For `W` a clopen containing the preimage of `T`, the kernel of `A → RestrictClopen W`
is contained in the kernel of the algebra map into the colimit `Restriction T`. -/
lemma ker_algebraMap_restrictClopen_le
    {W : Clopens (PrimeSpectrum A)} (hW : ConnectedComponents.mk ⁻¹' T ≤ W) :
    RingHom.ker (algebraMap A (RestrictClopen W)) ≤
      RingHom.ker (algebraMap A (Restriction T)) := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  let ι : RestrictClopen W →ₐ[A] Restriction T :=
    (colimit.ι (Restriction.diag T) (Opposite.op ⟨W, hW⟩)).hom
  calc algebraMap A (Restriction T) a
      = ι (algebraMap A (RestrictClopen W) a) := (ι.commutes a).symm
    _ = ι 0 := by rw [ha]
    _ = 0 := map_zero _

/-- The image of `Spec(Restriction T) → Spec A` is the preimage of `T` under the projection
`Spec A → π₀(Spec A)`, whenever `T` is closed. -/
lemma range_algebraMap_specComap (h : IsClosed T) :
    Set.range (PrimeSpectrum.comap <| algebraMap A (Restriction T)) =
      ConnectedComponents.mk ⁻¹' T := by
  rw [range_comap_of_surjective _ _ (algebraMap_surjective T)]
  refine Set.Subset.antisymm ?_ ?_
  · -- ⊆: any prime in `V(ker)` lies in every clopen containing the preimage of `T`,
    -- hence in the intersection of all such clopens, which is the preimage of `T`
    -- by Stacks 04PL.
    intro p hp
    have hp_mem_W : ∀ (W : Clopens (PrimeSpectrum A)),
        ConnectedComponents.mk ⁻¹' T ≤ W → p ∈ (W : Set (PrimeSpectrum A)) := fun W hW ↦ by
      rw [← zeroLocus_ker_restrictClopen_eq W]
      exact zeroLocus_anti_mono (ker_algebraMap_restrictClopen_le (T := T) hW) hp
    obtain ⟨J, hJ⟩ := isClosed_and_iUnion_connectedComponent_eq_iff.mp
      ⟨h.preimage ConnectedComponents.continuous_coe,
        _, ConnectedComponents.iUnion_connectedComponent_preimage_mk T⟩
    rw [← hJ]
    simp only [Set.iInter_coe_set, Set.mem_iInter, Subtype.forall]
    intro V hV hVJ
    refine hp_mem_W ⟨V, hV⟩ ?_
    rw [← hJ]
    exact Set.iInter_subset_of_subset ⟨⟨V, hV⟩, hVJ⟩ le_rfl
  · -- ⊇: given `a ∈ ker(A → Restriction T)`, the equality criterion for filtered colimits
    -- yields a clopen `W ⊇ T` at which `a` already vanishes. Then `p ∈ W` forces `a ∈ p`.
    intro p hp
    rw [mem_zeroLocus]
    intro a ha
    rw [SetLike.mem_coe, RingHom.mem_ker] at ha
    let ι_top := colimit.ι (Restriction.diag T) (Opposite.op ⟨(⊤ : Clopens _), le_top⟩)
    have heq_in_colim : ι_top.hom (algebraMap A (RestrictClopen ⊤) a) =
        ι_top.hom (0 : RestrictClopen ⊤) :=
      (ι_top.hom.commutes a).trans (ha.trans (map_zero ι_top.hom).symm)
    obtain ⟨k, f, g, hfg⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff
        (Restriction.diag T ⋙ CategoryTheory.forget (CommAlgCat A))
        (isColimitOfPreserves (CategoryTheory.forget (CommAlgCat A))
          (colimit.isColimit (Restriction.diag T)))).mp heq_in_colim
    let W := k.unop.val
    have hW : ConnectedComponents.mk ⁻¹' T ≤ W := k.unop.property
    have hf_alg : (Restriction.diag T ⋙ CategoryTheory.forget (CommAlgCat A)).map f
        (algebraMap A (RestrictClopen ⊤) a) = algebraMap A (RestrictClopen W) a :=
      ((Restriction.diag T).map f).hom.commutes a
    have ha_zero : algebraMap A (RestrictClopen W) a = 0 := by
      rw [← hf_alg, hfg]
      exact map_zero ((Restriction.diag T).map g).hom
    have hker_le : RingHom.ker (algebraMap A (RestrictClopen W)) ≤ p.asIdeal := by
      rw [← SetLike.coe_subset_coe, ← PrimeSpectrum.mem_zeroLocus]
      exact zeroLocus_ker_restrictClopen_eq W ▸ hW hp
    exact hker_le (RingHom.mem_ker.mpr ha_zero)

/-- The map `Spec(Restriction T) → Spec A` is a closed embedding. -/
lemma isClosedEmbedding_algebraMap_specComap :
    IsClosedEmbedding (PrimeSpectrum.comap <| algebraMap A (Restriction T)) :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective (Restriction T)
    (algebraMap A (Restriction T)) (algebraMap_surjective T)

end Restriction

end Restriction

section Pullback

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] (S : DiscreteQuotient T)
  (f : C(T, ConnectedComponents (PrimeSpectrum A)))

def Z := Set.range fun t ↦ connectedComponentsMap (PrimeSpectrum.continuous_sigmaToPi fun _ ↦ A) <|
  connectedComponentsMap Prod.continuous_toSigma (prodMap.symm (mkHomeomorph _ (S.proj t), f t))

def Pullback := Restriction (Z S f)

namespace Pullback

instance commRing : CommRing (Pullback S f) :=
  inferInstanceAs <| CommRing <| Restriction (Z S f)

instance algebra' : Algebra (S → A) (Pullback S f) :=
  inferInstanceAs <| Algebra (S → A) <| Restriction (Z S f)

instance algebra : Algebra A (Pullback S f) :=
  Algebra.compHom _ (RingHom.pi fun _ : S ↦ RingHom.id A)

instance isScalarTower : IsScalarTower A (S → A) (Pullback S f) :=
  .of_algebraMap_eq' rfl

variable {T : Type u} [TopologicalSpace T] [CompactSpace T] (S : DiscreteQuotient T)
  (f : C(T, ConnectedComponents (PrimeSpectrum A)))

instance indZariski' : Algebra.IndZariski (S → A) (Pullback S f) :=
  inferInstanceAs <| Algebra.IndZariski (S → A) <| Restriction (Z S f)

instance indZariski : Algebra.IndZariski A (Pullback S f) :=
  .trans A (S → A) (Pullback S f)

theorem bijectiveOnStalks_algebraMap : (algebraMap A (Pullback S f)).BijectiveOnStalks :=
  Algebra.IndZariski.bijectiveOnStalks_algebraMap _ _

-- Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting for 1.123

end Pullback

end Pullback

section PullbackProfinite

/-!
## Modifying the connected components along a profinite map (Stacks 097D)

Given a ring `R` and a continuous map `i : T → π₀(Spec R)` from a profinite space, we
construct an ind-Zariski `R`-algebra `PullbackProfinite R T i` realizing the cartesian
square
```
Spec D --→ T
  |        |
  ↓        ↓
Spec R --→ π₀(Spec R)
```
of topological spaces. Following the identification
`Spec (LocallyConstant T R) ≃ₜ T × Spec R` (see `Proetale.Algebra.PullbackProfinite`),
the ring is obtained as the `Restriction` of `LocallyConstant T R` to the closed subset
of connected components lying on the graph of `i`. This computes the Stacks 097D
colimit `A^f_{π₀} = colim_q A^f_q` in a single step.
-/

open LocallyConstant TopCat

variable (R : Type u) [CommRing R]
variable (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [TotallyDisconnectedSpace T]
variable (i : C(T, ConnectedComponents (PrimeSpectrum R)))

namespace PullbackProfinite

/-- The graph of `i` inside `T × Spec R`. -/
def graph : Set (T × PrimeSpectrum R) :=
  {q | i q.1 = ConnectedComponents.mk q.2}

omit [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T] in
lemma isClosed_graph : IsClosed (graph R T i) :=
  isClosed_eq (i.continuous.comp continuous_fst)
    (ConnectedComponents.continuous_coe.comp continuous_snd)

/-- The set of primes of `LocallyConstant T R` lying on the graph of `i`. -/
def specGraph : Set (PrimeSpectrum (LocallyConstant T R)) :=
  toPrimeSpectrum '' graph R T i

lemma isClosed_specGraph : IsClosed (specGraph R T i) :=
  (homeomorphPrimeSpectrum (T := T) (R := R)).isClosedMap _ (isClosed_graph R T i)

/-- `specGraph` is a union of connected components: connected components of
`T × Spec R` are of the form `{t} × C` and both `i ∘ fst` and `π₀ ∘ snd` are constant
on them. -/
lemma connectedComponent_subset_specGraph {P : PrimeSpectrum (LocallyConstant T R)}
    (hP : P ∈ specGraph R T i) :
    connectedComponent P ⊆ specGraph R T i := by
  obtain ⟨⟨t, x⟩, hq, rfl⟩ := hP
  intro P' hP'
  set e := homeomorphPrimeSpectrum (T := T) (R := R) with he
  have h1 : e.symm P' ∈ connectedComponent (e.symm (toPrimeSpectrum (t, x))) :=
    e.symm.continuous.image_connectedComponent_subset _ ⟨P', hP', rfl⟩
  have h2 : e.symm (toPrimeSpectrum (t, x)) = (t, x) := e.symm_apply_apply (t, x)
  rw [h2, connectedComponent.prod, connectedComponent_eq_singleton] at h1
  have hfst : (e.symm P').1 = t := Set.mem_singleton_iff.mp h1.1
  have hmk : ConnectedComponents.mk (e.symm P').2 = ConnectedComponents.mk x :=
    ConnectedComponents.coe_eq_coe'.mpr h1.2
  refine ⟨e.symm P', ?_, e.apply_symm_apply P'⟩
  change i (e.symm P').1 = ConnectedComponents.mk (e.symm P').2
  rw [hfst, hmk]
  exact hq

/-- The closed subset of `π₀(Spec (LocallyConstant T R))` of components lying on the
graph of `i`. -/
def Z : Set (ConnectedComponents (PrimeSpectrum (LocallyConstant T R))) :=
  ConnectedComponents.mk '' specGraph R T i

lemma preimage_mk_Z : ConnectedComponents.mk ⁻¹' Z R T i = specGraph R T i := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro P ⟨P', hP', hmk⟩
  exact connectedComponent_subset_specGraph R T i hP'
    (ConnectedComponents.coe_eq_coe'.mp hmk.symm)

lemma isClosed_Z : IsClosed (Z R T i) :=
  ConnectedComponents.continuous_coe.isClosedMap _ (isClosed_specGraph R T i)

end PullbackProfinite

/-- The modification of the connected components of `Spec R` along the continuous map
`i : T → π₀(Spec R)` from a profinite space: an ind-Zariski `R`-algebra `D` with
`Spec D = Spec R ×_{π₀(Spec R)} T`, see `PullbackProfinite.isPullback`. This is the
ring `A^f_{π₀}` of Stacks 097D, realized as the restriction of `LocallyConstant T R`
to the components on the graph of `i`. -/
@[stacks 097D]
def PullbackProfinite : Type u :=
  Restriction (PullbackProfinite.Z R T i)

namespace PullbackProfinite

instance commRing : CommRing (PullbackProfinite R T i) :=
  inferInstanceAs <| CommRing <| Restriction _

instance algebra' : Algebra (LocallyConstant T R) (PullbackProfinite R T i) :=
  inferInstanceAs <| Algebra _ <| Restriction _

instance algebra : Algebra R (PullbackProfinite R T i) :=
  Algebra.compHom _ (algebraMap R (LocallyConstant T R))

instance isScalarTower :
    IsScalarTower R (LocallyConstant T R) (PullbackProfinite R T i) :=
  .of_algebraMap_eq' rfl

instance indZariski' :
    Algebra.IndZariski (LocallyConstant T R) (PullbackProfinite R T i) :=
  inferInstanceAs <| Algebra.IndZariski _ <| Restriction _

instance indZariski : Algebra.IndZariski R (PullbackProfinite R T i) :=
  Algebra.IndZariski.trans R (LocallyConstant T R) (PullbackProfinite R T i)

lemma range_comap_algebraMap :
    Set.range (PrimeSpectrum.comap
      (algebraMap (LocallyConstant T R) (PullbackProfinite R T i))) = specGraph R T i :=
  (Restriction.range_algebraMap_specComap (isClosed_Z R T i)).trans
    (preimage_mk_Z R T i)

/-- The projection `Spec D → T`. -/
noncomputable def projT : C(PrimeSpectrum (PullbackProfinite R T i), T) :=
  ⟨fun y ↦ ((homeomorphPrimeSpectrum (T := T) (R := R)).symm
      (PrimeSpectrum.comap (algebraMap (LocallyConstant T R) (PullbackProfinite R T i)) y)).1,
    continuous_fst.comp ((homeomorphPrimeSpectrum (T := T) (R := R)).symm.continuous.comp
      (PrimeSpectrum.continuous_comap _))⟩

/-- The structure map `Spec D → Spec R`. -/
def projSpec : C(PrimeSpectrum (PullbackProfinite R T i), PrimeSpectrum R) :=
  ⟨PrimeSpectrum.comap (algebraMap R (PullbackProfinite R T i)),
    PrimeSpectrum.continuous_comap _⟩

omit [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T] in
lemma comap_algebraMap_comap (y : PrimeSpectrum (PullbackProfinite R T i)) :
    PrimeSpectrum.comap (algebraMap R (LocallyConstant T R))
      (PrimeSpectrum.comap
        (algebraMap (LocallyConstant T R) (PullbackProfinite R T i)) y) =
      PrimeSpectrum.comap (algebraMap R (PullbackProfinite R T i)) y := by
  rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq]

/-- `Spec D` is homeomorphic to the fiber product of `i : T → π₀(Spec R)` and
`Spec R → π₀(Spec R)`, realized as a subspace of `T × Spec R`. -/
noncomputable def fiberHomeo :
    PrimeSpectrum (PullbackProfinite R T i) ≃ₜ
      {q : T × PrimeSpectrum R // i q.1 = ConnectedComponents.mk q.2} :=
  (((Restriction.isClosedEmbedding_algebraMap_specComap
      (T := Z R T i)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_comap_algebraMap R T i))).trans
    ((homeomorphPrimeSpectrum (T := T) (R := R)).image (graph R T i)).symm)

lemma coe_fiberHomeo (y : PrimeSpectrum (PullbackProfinite R T i)) :
    (fiberHomeo R T i y : T × PrimeSpectrum R) =
      (homeomorphPrimeSpectrum (T := T) (R := R)).symm
        (PrimeSpectrum.comap
          (algebraMap (LocallyConstant T R) (PullbackProfinite R T i)) y) :=
  rfl

lemma fst_fiberHomeo (y : PrimeSpectrum (PullbackProfinite R T i)) :
    (fiberHomeo R T i y).val.1 = projT R T i y := by
  rw [coe_fiberHomeo]
  rfl

lemma snd_fiberHomeo (y : PrimeSpectrum (PullbackProfinite R T i)) :
    (fiberHomeo R T i y).val.2 = projSpec R T i y := by
  rw [coe_fiberHomeo, homeomorphPrimeSpectrum_symm_snd, comap_algebraMap_comap]
  rfl

/-- The square
```
Spec D --→ T
  |        |
  ↓        ↓
Spec R --→ π₀(Spec R)
```
is cartesian in the category of topological spaces. This is
`thm:modify-pi0-profinite-properties` (Stacks 097D) in the blueprint. -/
@[stacks 097D]
theorem isPullback :
    CategoryTheory.IsPullback (ofHom (projT R T i)) (ofHom (projSpec R T i)) (ofHom i)
      (ofHom ⟨ConnectedComponents.mk, ConnectedComponents.continuous_coe⟩) := by
  have hcomm : ofHom (projT R T i) ≫ ofHom i = ofHom (projSpec R T i) ≫
      ofHom ⟨ConnectedComponents.mk, ConnectedComponents.continuous_coe⟩ := by
    ext y
    change i (projT R T i y) = ConnectedComponents.mk (projSpec R T i y)
    rw [← fst_fiberHomeo, ← snd_fiberHomeo]
    exact (fiberHomeo R T i y).property
  refine CategoryTheory.IsPullback.of_iso_pullback ⟨hcomm⟩
    (isoOfHomeo (fiberHomeo R T i) ≪≫ (pullbackIsoProdSubtype _ _).symm) ?_ ?_
  · rw [CategoryTheory.Iso.trans_hom, CategoryTheory.Category.assoc, CategoryTheory.Iso.symm_hom,
      pullbackIsoProdSubtype_inv_fst]
    ext y
    exact fst_fiberHomeo R T i y
  · rw [CategoryTheory.Iso.trans_hom, CategoryTheory.Category.assoc, CategoryTheory.Iso.symm_hom,
      pullbackIsoProdSubtype_inv_snd]
    refine TopCat.hom_ext (ContinuousMap.ext fun y ↦ ?_)
    exact snd_fiberHomeo R T i y

lemma projSpec_surjective (hi : Function.Surjective i) :
    Function.Surjective (projSpec R T i) := by
  intro x
  obtain ⟨t, ht⟩ := hi (ConnectedComponents.mk x)
  refine ⟨(fiberHomeo R T i).symm ⟨(t, x), ht⟩, ?_⟩
  have h := snd_fiberHomeo R T i ((fiberHomeo R T i).symm ⟨(t, x), ht⟩)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

lemma faithfullyFlat (hi : Function.Surjective i) :
    Module.FaithfullyFlat R (PullbackProfinite R T i) := by
  rw [← RingHom.faithfullyFlat_algebraMap_iff,
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  exact ⟨RingHom.flat_algebraMap_iff.mpr inferInstance, projSpec_surjective R T i hi⟩

end PullbackProfinite

end PullbackProfinite

end WContractification

end

section Retraction

open WContractification Topology

variable {R : Type u} [CommRing R]

/-- Auxiliary step for `exists_retraction_of_bijectiveOnStalks`: if `R → S` is a map of
w-local rings that is bijective on stalks, maps closed points of `Spec S` to closed points of
`Spec R`, and if there is a closed subset `T ⊆ π₀(Spec S)` mapping bijectively onto
`π₀(Spec R)`, then `R → S` has a retraction. The retraction is obtained by restricting `S` to
the components in `T` (via `WContractification.Restriction`) and showing that the resulting
map `R → Restriction T` is bijective. -/
private theorem exists_retraction_of_isClosed_of_bijOn [IsWLocalRing R]
    {S : Type u} [CommRing S] [Algebra R S] [IsWLocalRing S]
    (hbos : (algebraMap R S).BijectiveOnStalks)
    (hcl : ∀ y ∈ closedPoints (PrimeSpectrum S),
      PrimeSpectrum.comap (algebraMap R S) y ∈ closedPoints (PrimeSpectrum R))
    (T : Set (ConnectedComponents (PrimeSpectrum S))) (hT : IsClosed T)
    (hsurjT : ∀ c : ConnectedComponents (PrimeSpectrum R), ∃ t ∈ T,
      (PrimeSpectrum.continuous_comap (algebraMap R S)).connectedComponentsMap t = c)
    (hinjT : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
      (PrimeSpectrum.continuous_comap (algebraMap R S)).connectedComponentsMap t₁ =
        (PrimeSpectrum.continuous_comap (algebraMap R S)).connectedComponentsMap t₂ →
      t₁ = t₂) :
    ∃ f : S →+* R, f.comp (algebraMap R S) = RingHom.id R := by
  let : Algebra R (Restriction T) := Algebra.compHom _ (algebraMap R S)
  have : IsScalarTower R S (Restriction T) := .of_algebraMap_eq' rfl
  have : IsWLocalRing (Restriction T) :=
    .of_surjective (Restriction.algebraMap_surjective T)
  -- The triangle of spectra commutes.
  have htower : ∀ w : PrimeSpectrum (Restriction T),
      PrimeSpectrum.comap (algebraMap R (Restriction T)) w =
        PrimeSpectrum.comap (algebraMap R S)
          (PrimeSpectrum.comap (algebraMap S (Restriction T)) w) := fun w ↦ by
    rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq]
  -- `Spec (Restriction T) → Spec S` is a closed embedding with range `mk ⁻¹' T`.
  have hε : IsClosedEmbedding (PrimeSpectrum.comap (algebraMap S (Restriction T))) :=
    Restriction.isClosedEmbedding_algebraMap_specComap
  have hrange : Set.range (PrimeSpectrum.comap (algebraMap S (Restriction T))) =
      ConnectedComponents.mk ⁻¹' T :=
    Restriction.range_algebraMap_specComap hT
  -- The range is stable under specialization, being a union of connected components.
  have hstable : StableUnderSpecialization
      (Set.range (PrimeSpectrum.comap (algebraMap S (Restriction T)))) := by
    rw [hrange]
    intro x y hxy hx
    rw [Set.mem_preimage] at hx ⊢
    rwa [← hxy.connectedComponents_mk_eq]
  -- Hence `Spec (Restriction T) → Spec S` maps closed points to closed points.
  have hεcl : ∀ w ∈ closedPoints (PrimeSpectrum (Restriction T)),
      PrimeSpectrum.comap (algebraMap S (Restriction T)) w ∈
        closedPoints (PrimeSpectrum S) := fun w hw ↦
    mem_closedPoints_iff.mpr
      (hε.isEmbedding.isClosed_singleton hstable (mem_closedPoints_iff.mp hw))
  -- Points of `Spec (Restriction T)` lie in components belonging to `T`.
  have hmkT : ∀ w : PrimeSpectrum (Restriction T),
      ConnectedComponents.mk (PrimeSpectrum.comap (algebraMap S (Restriction T)) w) ∈ T := by
    intro w
    have hmem : PrimeSpectrum.comap (algebraMap S (Restriction T)) w ∈
        Set.range (PrimeSpectrum.comap (algebraMap S (Restriction T))) :=
      Set.mem_range_self w
    rwa [hrange] at hmem
  -- Compatibility of the two `π₀`-maps.
  have hπcomm : ∀ w : PrimeSpectrum (Restriction T),
      (PrimeSpectrum.continuous_comap (algebraMap R S)).connectedComponentsMap
        (ConnectedComponents.mk (PrimeSpectrum.comap (algebraMap S (Restriction T)) w)) =
      ConnectedComponents.mk (PrimeSpectrum.comap (algebraMap R (Restriction T)) w) := by
    intro w
    rw [Continuous.connectedComponentsMap_mk, htower]
  -- The algebra map `R → Restriction T` is a w-local ring map.
  have hwlocal : (algebraMap R (Restriction T)).IsWLocal := by
    refine ⟨PrimeSpectrum.isSpectralMap_comap _, fun w hw ↦ ?_⟩
    rw [Set.mem_preimage, htower]
    exact hcl _ (hεcl w hw)
  -- It is bijective on stalks.
  have hbosB : (algebraMap R (Restriction T)).BijectiveOnStalks := by
    rw [IsScalarTower.algebraMap_eq R S (Restriction T)]
    exact hbos.comp (Algebra.IndZariski.bijectiveOnStalks_algebraMap S (Restriction T))
  -- It is bijective on connected components.
  have hbijπ₀ : Function.Bijective
      (PrimeSpectrum.continuous_comap (algebraMap R (Restriction T))).connectedComponentsMap := by
    constructor
    · -- Injectivity: every component of the w-local `Spec (Restriction T)` contains a
      -- unique closed point; images of these closed points in `π₀(Spec S)` lie in `T`,
      -- where the comparison with `π₀(Spec R)` is injective by assumption.
      intro c₁ c₂ heq
      obtain ⟨⟨w₁, hw₁⟩, hc₁⟩ :=
        (WLocalSpace.isHomeomorph_connectedComponents_closedPoints
          (PrimeSpectrum (Restriction T))).bijective.2 c₁
      obtain ⟨⟨w₂, hw₂⟩, hc₂⟩ :=
        (WLocalSpace.isHomeomorph_connectedComponents_closedPoints
          (PrimeSpectrum (Restriction T))).bijective.2 c₂
      rw [← hc₁, ← hc₂] at heq ⊢
      have heq' : ConnectedComponents.mk
            (PrimeSpectrum.comap (algebraMap R (Restriction T)) w₁) =
          ConnectedComponents.mk
            (PrimeSpectrum.comap (algebraMap R (Restriction T)) w₂) := heq
      have hkey : PrimeSpectrum.comap (algebraMap S (Restriction T)) w₁ =
          PrimeSpectrum.comap (algebraMap S (Restriction T)) w₂ :=
        WLocalSpace.closedPoints_eq_of_mk_eq (hεcl w₁ hw₁) (hεcl w₂ hw₂)
          (hinjT _ (hmkT w₁) _ (hmkT w₂) (by rw [hπcomm w₁, hπcomm w₂, heq']))
      have hw : w₁ = w₂ := hε.injective hkey
      subst hw
      rfl
    · -- Surjectivity: a component of `Spec R` is hit by some `t ∈ T`, and `mk ⁻¹' T` is
      -- the range of `Spec (Restriction T) → Spec S`.
      intro c
      obtain ⟨t, htT, hπt⟩ := hsurjT c
      obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe t
      have hx₀mem : x₀ ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Restriction T))) := by
        rw [hrange, Set.mem_preimage, hx₀]
        exact htT
      obtain ⟨w, hw⟩ := hx₀mem
      refine ⟨ConnectedComponents.mk w, ?_⟩
      calc (PrimeSpectrum.continuous_comap
            (algebraMap R (Restriction T))).connectedComponentsMap (ConnectedComponents.mk w)
          = ConnectedComponents.mk (PrimeSpectrum.comap (algebraMap R (Restriction T)) w) :=
            Continuous.connectedComponentsMap_mk _ w
        _ = (PrimeSpectrum.continuous_comap (algebraMap R S)).connectedComponentsMap
            (ConnectedComponents.mk (PrimeSpectrum.comap (algebraMap S (Restriction T)) w)) :=
            (hπcomm w).symm
        _ = c := by rw [hw, hx₀]; exact hπt
  -- Conclude: `R → Restriction T` is bijective, and inverting it gives the retraction.
  have hbij : Function.Bijective (algebraMap R (Restriction T)) :=
    hwlocal.bijective_of_bijective hbosB hbijπ₀
  let e : R ≃+* Restriction T := RingEquiv.ofBijective _ hbij
  refine ⟨e.symm.toRingHom.comp (algebraMap S (Restriction T)), ?_⟩
  refine RingHom.ext fun r ↦ ?_
  change e.symm (algebraMap S (Restriction T) (algebraMap R S r)) = r
  rw [← IsScalarTower.algebraMap_apply R S (Restriction T)]
  exact e.symm_apply_apply r

/-- Stacks 09AZ (second part of the proof of (3) => (1)), blueprint
`thm:ff-identifies-local-rings-plus-c-has-retraction-if`: a faithfully flat map identifying
local rings from a w-local ring with extremally disconnected π₀ to a w-local ring whose
closed points are cut out by the pulled-back ideal has a retraction. -/
@[stacks 09AZ "second part of the proof of (3) => (1)"]
theorem exists_retraction_of_bijectiveOnStalks [IsWLocalRing R]
    [ExtremallyDisconnected (ConnectedComponents (PrimeSpectrum R))]
    {I : Ideal R} (hI : zeroLocus (I : Set R) = closedPoints (PrimeSpectrum R))
    {S : Type u} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [Algebra.BijectiveOnStalks R S] [IsWLocalRing S]
    (hS : zeroLocus ((I.map (algebraMap R S) : Ideal S) : Set S) =
      closedPoints (PrimeSpectrum S)) :
    ∃ f : S →+* R, f.comp (algebraMap R S) = RingHom.id R := by
  -- Closed points of `Spec S` lie over closed points of `Spec R`.
  have hcl : ∀ y ∈ closedPoints (PrimeSpectrum S),
      PrimeSpectrum.comap (algebraMap R S) y ∈ closedPoints (PrimeSpectrum R) := by
    intro y hy
    rw [← hS, mem_zeroLocus] at hy
    rw [← hI, mem_zeroLocus]
    intro a ha
    exact Ideal.mem_comap.mpr (hy (Ideal.mem_map_of_mem _ ha))
  -- `π₀(Spec S) → π₀(Spec R)` admits a continuous section by Gleason's theorem, since the
  -- target is extremally disconnected and the map is surjective by faithful flatness.
  obtain ⟨ρ, hρcont, hρ⟩ :=
    (CompactT2.ExtremallyDisconnected.projective
        (A := ConnectedComponents (PrimeSpectrum R)))
      continuous_id
      (PrimeSpectrum.continuous_comap (algebraMap R S)).connectedComponentsMap_continuous
      ((PrimeSpectrum.continuous_comap (algebraMap R S)).connectedComponentsMap_surjective
        PrimeSpectrum.comap_surjective_of_faithfullyFlat)
  -- The range of the section is a closed set of components mapping bijectively onto
  -- `π₀(Spec R)`.
  refine exists_retraction_of_isClosed_of_bijOn
    (RingHom.bijectiveOnStalks_algebraMap.mpr ‹_›) hcl (Set.range ρ)
    (isCompact_range hρcont).isClosed
    (fun c ↦ ⟨ρ c, Set.mem_range_self c, congrFun hρ c⟩) ?_
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ h
  have h₁ := congrFun hρ c₁
  have h₂ := congrFun hρ c₂
  simp only [Function.comp_apply, id_eq] at h₁ h₂
  rw [h₁, h₂] at h
  rw [h]

end Retraction

variable {R : Type u} [CommRing R]

/--
Let `R` be a w-contractible ring and `I` an ideal of `R` cutting out the set `X^c` of closed
points in `Spec R`. Then every faithfully flat ind-étale map `R →+* S` with `S` w-local and
whose closed points of `Spec S` are exactly `V(IB)` has a retraction.
-/
theorem IsWContractibleRing.exists_retraction_of_zeroLocus_map_eq_closedPoints
    [IsWContractibleRing R]
    {I : Ideal R} (hI : zeroLocus I = closedPoints (PrimeSpectrum R)) {S : Type u} [CommRing S]
    [Algebra R S] [Algebra.IndEtale R S] [Module.FaithfullyFlat R S] [IsWLocalRing S]
    (hS : zeroLocus (I.map (algebraMap R S)) = closedPoints (PrimeSpectrum S)) :
    ∃ (f : S →+* R), f.comp (algebraMap R S) = RingHom.id R := by
  -- thm:ind-etale-plus-c-has-retraction-if-w-contractible
  have : ExtremallyDisconnected (ConnectedComponents (PrimeSpectrum R)) :=
    IsWContractibleRing.extremallyDisconnected_connectedComponents
  -- `R → S` identifies local rings: it is weakly étale (being ind-étale) and every prime of
  -- `S` is contained in a maximal ideal lying over a maximal ideal of `R`, at which the local
  -- ring of the w-strictly local ring `R` is strictly henselian.
  have : Algebra.BijectiveOnStalks R S := by
    refine Algebra.WeaklyEtale.bijectiveOnStalks fun q hq ↦ ?_
    obtain ⟨n, hnmax, hqn⟩ := q.exists_le_maximal hq.ne_top
    have hnp : n.IsPrime := hnmax.isPrime
    have hncl : (⟨n, hnp⟩ : PrimeSpectrum S) ∈ closedPoints (PrimeSpectrum S) :=
      mem_closedPoints_iff.mpr
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hnmax)
    rw [← hS, mem_zeroLocus] at hncl
    have hm : (⟨n.comap (algebraMap R S), hnp.comap _⟩ : PrimeSpectrum R) ∈
        closedPoints (PrimeSpectrum R) := by
      rw [← hI, mem_zeroLocus]
      intro a ha
      exact Ideal.mem_comap.mpr (hncl (Ideal.mem_map_of_mem _ ha))
    have : (n.comap (algebraMap R S)).IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp (mem_closedPoints_iff.mp hm)
    exact ⟨n, hnp, hqn,
      IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization (n.comap (algebraMap R S))⟩
  exact exists_retraction_of_bijectiveOnStalks hI hS

variable (R)

/-- If `R` is w-contractible, every faithfully flat, ind-étale map `R →+* S` has a retraction. -/
theorem IsWContractibleRing.exists_retraction [IsWContractibleRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Algebra.IndEtale R S] [Module.FaithfullyFlat R S] :
    ∃ (f : S →+* R), f.comp (algebraMap R S) = RingHom.id R := by
  let I := vanishingIdeal (closedPoints (PrimeSpectrum R))
  have hI : zeroLocus I = closedPoints (PrimeSpectrum R) := by
    rw [zeroLocus_vanishingIdeal_eq_closure,
      IsClosed.closure_eq IsWLocalRing.wLocalSpace_primeSpectrum.isClosed_closedPoints]
  let Z := { q : PrimeSpectrum S // q ∈ zeroLocus (I.map (algebraMap R S)) }
  let A := ∀ q : Z, q.val.asIdeal.ResidueField
  let S' := HenselizationAlong CommRingCat.isLocalIso.{u} S A
  let : Algebra R S' := Algebra.compHom S' (algebraMap R S)
  have : IsScalarTower R S S' := .of_algebraMap_eq' rfl
  have : Algebra.IndZariski S S' := HenselizationAlong.indZariski S A
  have : Algebra.IndEtale R S' := Algebra.IndEtale.trans R S S'
  have : Algebra.WeaklyEtale R S' := Algebra.IndEtale.weaklyEtale
  have hZ : (HenselizationAlong.toBase CommRingCat.isLocalIso.{u} S A).toRingHom.IsZariskian :=
    HenselizationAlong.isZariskian_toBase S A
  have : Module.FaithfullyFlat R S' := by
    rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
    refine ⟨inferInstance, fun J hJ ↦ ?_⟩
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    have hm_cl : (⟨m, hm.isPrime⟩ : PrimeSpectrum R) ∈ zeroLocus I := by
      rw [hI, mem_closedPoints_iff]
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm
    obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := S)
      ⟨m, hm.isPrime⟩
    have hqZ : q ∈ zeroLocus (I.map (algebraMap R S)) := by
      intro x hx
      refine Ideal.map_le_iff_le_comap.mpr ?_ hx
      change I ≤ (PrimeSpectrum.comap (algebraMap R S) q).asIdeal
      rw [hq]
      exact hm_cl
    let πq : S' →+* q.asIdeal.ResidueField :=
      (Pi.evalRingHom (fun z : Z ↦ z.val.asIdeal.ResidueField) ⟨q, hqZ⟩).comp
        (HenselizationAlong.toBase CommRingCat.isLocalIso.{u} S A).toRingHom
    have hker_comap : (RingHom.ker πq).comap (algebraMap R S') = m := by
      ext r
      change πq (algebraMap R S' r) = 0 ↔ r ∈ m
      rw [IsScalarTower.algebraMap_apply R S S', RingHom.comp_apply, AlgHom.toRingHom_eq_ofClass,
        RingHom.coe_ofClass,
        AlgHom.commutes (HenselizationAlong.toBase CommRingCat.isLocalIso.{u} S A),
        Pi.evalRingHom_apply, Pi.algebraMap_apply, Ideal.algebraMap_residueField_eq_zero]
      change algebraMap R S r ∈ q.asIdeal ↔ r ∈ m
      rw [← Ideal.mem_comap]
      exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hq) r
    have hker_prime : (RingHom.ker πq).IsPrime := RingHom.ker_isPrime πq
    intro htop
    have h1 : (1 : S') ∈ J • (⊤ : Submodule R S') := htop.symm ▸ Submodule.mem_top
    have hle : J • (⊤ : Submodule R S') ≤ (RingHom.ker πq).restrictScalars R := by
      rw [Submodule.smul_le]
      intro r hr x _
      change algebraMap R S' r * x ∈ RingHom.ker πq
      exact Ideal.mul_mem_right x _ (by
        rw [← Ideal.mem_comap, hker_comap]
        exact hJm hr)
    exact hker_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one)
  have hcl : zeroLocus (I.map (algebraMap R S')) = closedPoints (PrimeSpectrum S') := by
    ext p
    constructor
    · intro hp
      rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      let p₀ : Ideal R := p.asIdeal.comap (algebraMap R S')
      have hp₀_cl : (⟨p₀, inferInstance⟩ : PrimeSpectrum R) ∈ zeroLocus I :=
        Ideal.map_le_iff_le_comap.mp hp
      rw [hI, mem_closedPoints_iff] at hp₀_cl
      have hp₀_max : p₀.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hp₀_cl
      let : Field (R ⧸ p₀) := Ideal.Quotient.field p₀
      have : Ring.AbsolutelyFlat ((R ⧸ p₀) ⊗[R] S') :=
        .of_flat_lmul' (R ⧸ p₀) ((R ⧸ p₀) ⊗[R] S') (Algebra.WeaklyEtale.flat_lmul' _ _)
      let f₁ : (R ⧸ p₀) →ₐ[R] S' ⧸ p.asIdeal :=
        Ideal.Quotient.liftₐ p₀ (Algebra.ofId R (S' ⧸ p.asIdeal)) fun r hr ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr hr
      let φ : ((R ⧸ p₀) ⊗[R] S') →ₐ[R] S' ⧸ p.asIdeal :=
        Algebra.TensorProduct.lift f₁ (Ideal.Quotient.mkₐ R p.asIdeal) fun _ _ ↦ mul_comm _ _
      have hφ_surj : Function.Surjective φ := fun y ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨1 ⊗ₜ s, by simp [φ]⟩
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      refine ⟨exists_pair_ne _, mul_comm, fun {x} hx ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hφ_surj x
      obtain ⟨u, hu⟩ := Ring.AbsolutelyFlat.exists_eq_mul_self_mul a
      have hmul : φ a = φ a * φ a * φ u := by
        simpa [map_mul] using congrArg φ hu
      have h1 : φ a * (φ a * φ u - 1) = 0 := by
        rw [mul_sub, mul_one, ← mul_assoc, ← hmul, sub_self]
      have hinv : φ a * φ u = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx)
      exact ⟨φ u, hinv⟩
    · intro hp
      have hm : p.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp (mem_closedPoints_iff.mp hp)
      have hle : I.map (algebraMap R S') ≤ Ideal.jacobson (⊥ : Ideal S') := by
        rw [hZ.jacobson_eq_ker, Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker]
        funext q
        change (HenselizationAlong.toBase CommRingCat.isLocalIso.{u} S A)
          (algebraMap S S' (algebraMap R S r)) q = 0
        rw [AlgHom.commutes]
        exact Ideal.algebraMap_residueField_eq_zero.mpr (q.property (Ideal.mem_map_of_mem _ hr))
      exact fun x hx ↦
        RingHom.IsZariskian.mem_maximal_of_mem_jacobson_bot (m := p.asIdeal) (hle hx)
  have : IsWLocalRing S' := hZ.isWLocalRing
  obtain ⟨g, hg⟩ := IsWContractibleRing.exists_retraction_of_zeroLocus_map_eq_closedPoints hI hcl
  use g.comp (algebraMap S S')
  simp only [RingHom.comp_assoc]
  exact hg

/-- Any w-strictly-local ring has an ind-Zariski, faithfully flat cover that is
w-contractible.

Following the blueprint (`thm:ind-etale-w-contractible-cover-of-w-strictly-local`,
Stacks 0983): choose an extremally disconnected cover `T → π₀(Spec R)` (Gleason), let
`D` be the ind-Zariski `R`-algebra realizing `Spec D = Spec R ×_{π₀(Spec R)} T` from
`WContractification.PullbackProfinite` (Stacks 097D). Then `Spec D` is w-local with
closed points lying over closed points of `Spec R` (Stacks 096C), so the local rings
of `D` at maximal ideals are isomorphic to those of `R` (ind-Zariski maps identify
local rings) and hence strictly henselian; finally `π₀(Spec D) ≃ T` is extremally
disconnected. -/
lemma exists_isWContractibleRing_of_isWStrictlyLocal
    [IsWStrictlyLocalRing R] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Algebra.IndZariski R S ∧ Module.FaithfullyFlat R S ∧ IsWContractibleRing S := by
  classical
  -- The extremally disconnected cover of `π₀(Spec R)`, by Gleason's theorem.
  let X₀ : CompHaus := CompHaus.of (ConnectedComponents (PrimeSpectrum R))
  let pres := CompHaus.projectivePresentation X₀
  have : CategoryTheory.Projective pres.p := pres.projective
  have hED : ExtremallyDisconnected pres.p := inferInstance
  let T : Type u := pres.p
  let i : C(T, ConnectedComponents (PrimeSpectrum R)) :=
    CategoryTheory.ConcreteCategory.hom pres.f
  have hi : Function.Surjective i :=
    (CompHaus.epi_iff_surjective pres.f).mp pres.epi
  -- The Stacks 097D modification of `Spec R` along `i`.
  let D := WContractification.PullbackProfinite R T i
  have pb := WContractification.PullbackProfinite.isPullback R T i
  -- `Spec D` is w-local (Stacks 096C).
  have : WLocalSpace (PrimeSpectrum D) :=
    ConnectedComponents.wlocalSpace_of_isPullback pb
  have : IsWLocalRing D := ⟨inferInstance⟩
  have hbos : Algebra.BijectiveOnStalks R D :=
    RingHom.bijectiveOnStalks_algebraMap.mp <|
      RingHom.IndZariski.bijectiveOnStalks
        ((RingHom.IndZariski.algebraMap_iff (R := R) (S := D)).mpr inferInstance)
  -- The local rings of `D` at maximal ideals are strictly henselian: maximal ideals
  -- of `D` lie over maximal ideals of `R` and `R → D` identifies local rings.
  have : IsWStrictlyLocalRing D := by
    refine ⟨fun m hm ↦ ?_⟩
    have : m.IsPrime := hm.isPrime
    set y : PrimeSpectrum D := ⟨m, inferInstance⟩
    have hy : y ∈ closedPoints (PrimeSpectrum D) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr hm
    have hpre :=
      ConnectedComponents.preimage_closedPoints_eq_closedPoints_of_isPullback pb
    have hxc : WContractification.PullbackProfinite.projSpec R T i y ∈
        closedPoints (PrimeSpectrum R) := by
      rw [← hpre] at hy
      exact hy
    have hn : (m.comap (algebraMap R D)).IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hxc
    have := IsWStrictlyLocalRing.isStrictlyHenselianLocalRing_localization
      (R := R) (m.comap (algebraMap R D))
    exact IsStrictlyHenselianLocalRing.of_ringEquiv
      (RingEquiv.ofBijective _ (hbos.bijective_localRingHom m))
  -- `π₀(Spec D) ≃ T` is extremally disconnected.
  have : ExtremallyDisconnected (ConnectedComponents (PrimeSpectrum D)) := by
    have hlift := ConnectedComponents.isHomeomorph_lift_of_isPullback pb
    exact extremallyDisconnected_of_homeo hlift.homeomorph.symm
  exact ⟨D, inferInstance, inferInstance, inferInstance,
    WContractification.PullbackProfinite.faithfullyFlat R T i hi,
    { extremallyDisconnected_connectedComponents := inferInstance }⟩

/-- Any ring has an ind-étale, faithfully flat cover that is w-contractible, given directly
by the generalized Henselization `HenselizationAlong.WContractibleCover R`. -/
theorem exists_isWContractibleRing :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Algebra.IndEtale R S ∧ Module.FaithfullyFlat R S ∧ IsWContractibleRing S :=
  ⟨HenselizationAlong.WContractibleCover R, inferInstance, inferInstance, inferInstance,
    inferInstance, { extremallyDisconnected_connectedComponents := inferInstance }⟩

/-- Any ring has an ind-étale, faithfully flat cover for which every ind-étale
faithfully flat cover splits, proved directly from `HenselizationAlong.WContractibleCover`. -/
theorem exists_forall_exists_retraction :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Algebra.IndEtale R S ∧ Module.FaithfullyFlat R S ∧
      ∀ (T : Type u) [CommRing T] [Algebra S T] [Algebra.IndEtale S T] [Module.FaithfullyFlat S T],
        ∃ (f : T →+* S), f.comp (algebraMap S T) = RingHom.id S :=
  ⟨HenselizationAlong.WContractibleCover R, inferInstance, inferInstance, inferInstance,
    inferInstance, fun T _ _ _ _ ↦ HenselizationAlong.WContractibleCover.exists_retraction R T⟩
