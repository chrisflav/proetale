import Mathlib.Topology.Sober

theorem Homeomorph.quasiSober {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] (f : X ≃ₜ Y) : QuasiSober Y :=
  f.symm.isClosedEmbedding.quasiSober

/-- The product of two quasi-sober spaces is quasi-sober. -/
-- put this at end of the file
instance QuasiSober.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [QuasiSober Y] : QuasiSober (X × Y) := by
  refine ⟨fun {S} hS hSclosed => ?_⟩
  have hX := hS.image Prod.fst continuous_fst.continuousOn
  have hY := hS.image Prod.snd continuous_snd.continuousOn
  have hx₀ := hX.isGenericPoint_genericPoint_closure
  have hy₀ := hY.isGenericPoint_genericPoint_closure
  suffices hmem : (hX.genericPoint, hY.genericPoint) ∈ S by
    refine ⟨_, (closure_minimal (Set.singleton_subset_iff.mpr hmem) hSclosed).antisymm ?_⟩
    rw [← Set.singleton_prod_singleton, closure_prod_eq, hx₀.def, hy₀.def]
    exact fun ⟨a, b⟩ hab => ⟨subset_closure ⟨_, hab, rfl⟩, subset_closure ⟨_, hab, rfl⟩⟩
  by_contra hmem
  obtain ⟨U, V, hU, hV, hx₀U, hy₀V, hUV⟩ :=
    isOpen_prod_iff.mp hSclosed.isOpen_compl _ _ hmem
  have : S ⊆ (Uᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Vᶜ) := fun ⟨a, b⟩ hab => by
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, true_and]
    by_contra h; push Not at h; exact hUV (Set.mk_mem_prod h.1 h.2) hab
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hS.isPreirreducible) _ _
    (hU.isClosed_compl.prod isClosed_univ) (isClosed_univ.prod hV.isClosed_compl) this with h | h
  · have : Prod.fst '' S ⊆ Uᶜ := Set.image_subset_iff.mpr fun p hp => (h hp).1
    exact closure_minimal this hU.isClosed_compl
      (hx₀.def ▸ subset_closure (Set.mem_singleton _)) hx₀U
  · have : Prod.snd '' S ⊆ Vᶜ := Set.image_subset_iff.mpr fun p hp => (h hp).2
    exact closure_minimal this hV.isClosed_compl
      (hy₀.def ▸ subset_closure (Set.mem_singleton _)) hy₀V
