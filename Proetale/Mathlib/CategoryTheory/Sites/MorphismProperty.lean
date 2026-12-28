import Mathlib.CategoryTheory.Sites.MorphismProperty

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category C] {P : MorphismProperty C}

instance : P.precoverage.IsStableUnderSup where
  sup_mem_coverings hR hS Y f hf := by
    obtain (h|h) := hf
    · exact hR h
    · exact hS h

end CategoryTheory.MorphismProperty
