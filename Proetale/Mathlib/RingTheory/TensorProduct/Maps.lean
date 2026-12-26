import Mathlib.RingTheory.TensorProduct.Maps

open TensorProduct

namespace Algebra

lemma TensorProduct.lmul'_surjective {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] :
    Function.Surjective (Algebra.TensorProduct.lmul' (R := R) (S := S)) :=
  fun x ↦ ⟨1 ⊗ₜ x, by simp⟩

end Algebra
