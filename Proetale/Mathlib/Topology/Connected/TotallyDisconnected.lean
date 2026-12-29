import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Inseparable

variable {X : Type*} [TopologicalSpace X]

/-- A specialization induces equality of connected components. -/
lemma Specializes.connectedComponents_mk_eq {a b : X} (hab : a ⤳ b) :
    ConnectedComponents.mk a = ConnectedComponents.mk b :=
  ConnectedComponents.coe_eq_coe.mpr <| connectedComponent_eq <|
    isConnected_singleton.closure.subset_connectedComponent
      (subset_closure rfl) hab.mem_closure

/-- Any preimage under `ConnectedComponents.mk` is a union of connected components. -/
lemma ConnectedComponents.iUnion_connectedComponent_preimage_mk
    (T : Set (ConnectedComponents X)) :
    ⋃ x ∈ (ConnectedComponents.mk ⁻¹' T : Set X), connectedComponent x =
      ConnectedComponents.mk ⁻¹' T := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
  refine ⟨?_, fun hx ↦ ⟨x, hx, mem_connectedComponent⟩⟩
  rintro ⟨y, hy, hxy⟩
  exact (ConnectedComponents.coe_eq_coe'.mpr hxy) ▸ hy

theorem Continuous.connectedComponentsLift_injective {X : Type*} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] [TotallyDisconnectedSpace Y] {f : X → Y} (hf : Continuous f)
    (h : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) :
    Function.Injective (hf.connectedComponentsLift) := by
  intro a b hEq
  have hfib : hf.connectedComponentsLift ⁻¹' {hf.connectedComponentsLift a} =
      ConnectedComponents.mk '' (f ⁻¹' {hf.connectedComponentsLift a}) := by
    ext z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨x₁, hx₁, heq⟩
    change hf.connectedComponentsLift (ConnectedComponents.mk x) = hf.connectedComponentsLift a
    rw [← heq]
    exact hx₁
  have hpre : IsPreconnected (hf.connectedComponentsLift ⁻¹' {hf.connectedComponentsLift a}) := by
    rw [hfib]
    exact (h _).image _ ConnectedComponents.continuous_coe.continuousOn
  have hsub := hpre.subset_connectedComponent (x := a) rfl
  have hb : b ∈ connectedComponent a := hsub hEq.symm
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance a] at hb
  exact hb.symm

theorem IsClopen.connectedComponents_image_isClopen {U : Set X} (hU : IsClopen U) :
    IsClopen ((↑) '' U : Set (ConnectedComponents X)) := by
  rw [← ConnectedComponents.isQuotientMap_coe.isClopen_preimage,
    connectedComponents_preimage_image, hU.biUnion_connectedComponent_eq]
  exact hU

variable (S T : Type*) [TopologicalSpace S] [TopologicalSpace T]

theorem connectedComponent.prod (s : S) (t : T) :
    connectedComponent (s, t) = connectedComponent s ×ˢ connectedComponent t := by
  refine Set.Subset.antisymm (fun p hp ↦ ⟨?_, ?_⟩) ?_
  · exact (isConnected_connectedComponent.image _
      continuous_fst.continuousOn).subset_connectedComponent
      ⟨(s, t), mem_connectedComponent, rfl⟩ ⟨p, hp, rfl⟩
  · exact (isConnected_connectedComponent.image _
      continuous_snd.continuousOn).subset_connectedComponent
      ⟨(s, t), mem_connectedComponent, rfl⟩ ⟨p, hp, rfl⟩
  · exact (isConnected_connectedComponent.prod
      isConnected_connectedComponent).subset_connectedComponent
      ⟨mem_connectedComponent, mem_connectedComponent⟩

theorem ConnectedComponents.bijective_connectedComponentsLift_prod :
    Function.Bijective (Continuous.connectedComponentsLift
      (f := fun x : S × T ↦ (mk x.1, mk x.2)) (by continuity)) := by
  refine ⟨Continuous.connectedComponentsLift_injective _ ?_, ?_⟩
  · rintro ⟨c, d⟩
    obtain ⟨s, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe d
    have heq : (fun x : S × T ↦ (ConnectedComponents.mk x.1, ConnectedComponents.mk x.2)) ⁻¹'
        {(ConnectedComponents.mk s, ConnectedComponents.mk t)} =
        connectedComponent s ×ˢ connectedComponent t := by
      ext ⟨s', t'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_prod, ConnectedComponents.coe_eq_coe']
    rw [heq]
    exact isPreconnected_connectedComponent.prod isPreconnected_connectedComponent
  · rintro ⟨c, d⟩
    obtain ⟨s, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe d
    exact ⟨ConnectedComponents.mk (s, t), rfl⟩

theorem ConnectedComponents.isHomeomorph_connectedComponentsLift_prod
    [CompactSpace S] [CompactSpace T]
    [T2Space (ConnectedComponents S)] [T2Space (ConnectedComponents T)] :
    IsHomeomorph (Continuous.connectedComponentsLift
      (f := fun x : S × T ↦ (mk x.1, mk x.2)) (by continuity)) := by
  have hcont : Continuous (Continuous.connectedComponentsLift
      (f := fun x : S × T ↦ (mk x.1, mk x.2)) (by continuity)) :=
    Continuous.connectedComponentsLift_continuous (by continuity)
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hcont, hcont.isClosedMap, bijective_connectedComponentsLift_prod S T⟩

variable {S T} in
noncomputable def ConnectedComponents.prodMap
    [CompactSpace S] [CompactSpace T]
    [T2Space (ConnectedComponents S)] [T2Space (ConnectedComponents T)] :
    ConnectedComponents (S × T) ≃ₜ ConnectedComponents S × ConnectedComponents T :=
  IsHomeomorph.homeomorph (Continuous.connectedComponentsLift
    (by continuity)) (isHomeomorph_connectedComponentsLift_prod S T)

def ConnectedComponents.mkHomeomorph [TotallyDisconnectedSpace S] : S ≃ₜ ConnectedComponents S where
  toFun := mk
  invFun := continuous_id.connectedComponentsLift
  left_inv := fun _ => rfl
  right_inv := ConnectedComponents.surjective_coe.forall.2 fun _ => rfl
  continuous_toFun := continuous_coe
  continuous_invFun := continuous_id.connectedComponentsLift_continuous

theorem ConnectedComponents.isHomeomorph_mk [TotallyDisconnectedSpace S] :
    IsHomeomorph (ConnectedComponents.mk (X := S)) :=
  (ConnectedComponents.mkHomeomorph S).isHomeomorph

open CategoryTheory CategoryTheory.Limits

universe v u

/-- The inverse limit of a system of totally disconnected topological spaces is
totally disconnected. -/
instance TopCat.limitCone_pt_totallyDisconnectedSpace
    {J : Type v} [SmallCategory J] (F : J ⥤ TopCat.{max v u})
    [∀ j, TotallyDisconnectedSpace (F.obj j)] :
    TotallyDisconnectedSpace (TopCat.limitCone.{v, u} F).pt := by
  change TotallyDisconnectedSpace ({ u : ∀ j : J, F.obj j | _ } : Type _)
  exact Subtype.totallyDisconnectedSpace
