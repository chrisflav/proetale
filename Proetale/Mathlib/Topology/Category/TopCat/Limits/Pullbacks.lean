import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

universe u

open CategoryTheory Limits

lemma TopCat.prodFst_apply {X Y : TopCat.{u}} (x : X × Y) : TopCat.prodFst x = x.1 := by
  rfl

lemma TopCat.prodSnd_apply {X Y : TopCat.{u}} (x : X × Y) : TopCat.prodSnd x = x.2 := by
  rfl

-- after `TopCat.isEmbedding_pullback_to_prod`
@[stacks 08ZH]
theorem TopCat.isClosedEmbedding_pullback_to_prod {X Y Z : TopCat.{u}} [T2Space Z]
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    Topology.IsClosedEmbedding ⇑(prod.lift (pullback.fst f g) (pullback.snd f g)) := by
  refine ⟨isEmbedding_pullback_to_prod f g, ?_⟩
  rw [TopCat.range_pullback_to_prod]
  exact (t2_iff_isClosed_diagonal.mp ‹T2Space Z›).preimage
    ((map_continuous (prod.fst ≫ f).hom).prodMk (map_continuous (prod.snd ≫ g).hom))
