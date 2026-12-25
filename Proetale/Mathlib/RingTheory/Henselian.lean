import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Proetale.Mathlib.FieldTheory.IsSepClosed

-- Rename `HenselianRing` to `IsHenselianRing`, ``HenselianLocalRing` to `IsHenselianLocalRing`.

class IsStrictlyHenselianLocalRing (R : Type*) [CommRing R] : Prop
    extends HenselianLocalRing R where
  isSepClosed_residueField : IsSepClosed (IsLocalRing.ResidueField R)

instance (R : Type*) [CommRing R] [IsStrictlyHenselianLocalRing R] :
    IsSepClosed (IsLocalRing.ResidueField R) :=
  IsStrictlyHenselianLocalRing.isSepClosed_residueField

/-- A local ring is strictly Henselian if and only if it is Henselian and its residue
field is separably closed. -/
theorem isStrictlyHenselianLocalRing_iff_henselianLocalRing_and_isSepClosed
    (R : Type*) [CommRing R] [IsLocalRing R] :
    IsStrictlyHenselianLocalRing R ↔
      HenselianLocalRing R ∧ IsSepClosed (IsLocalRing.ResidueField R) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun h ↦ have := h.1; ⟨h.2⟩⟩

/-- `HenselianLocalRing` transfers along a ring isomorphism. -/
theorem HenselianLocalRing.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  have : IsLocalRing S := e.isLocalRing
  refine HenselianLocalRing.mk fun f hf a₀ hmem hunit => ?_
  let f' : Polynomial R := f.map e.symm.toRingHom
  have heval : f'.eval (e.symm a₀) = e.symm (f.eval a₀) :=
    Polynomial.eval_map_apply (p := f) e.symm.toRingHom a₀
  have hderiv : f'.derivative.eval (e.symm a₀) = e.symm (f.derivative.eval a₀) := by
    rw [Polynomial.derivative_map (f := e.symm.toRingHom)]
    exact Polynomial.eval_map_apply (p := f.derivative) e.symm.toRingHom a₀
  have hmem' : f'.eval (e.symm a₀) ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal] at hmem
    rw [heval, IsLocalRing.mem_maximalIdeal]
    intro hu
    exact hmem (by simpa using hu.map e)
  have hunit' : IsUnit (f'.derivative.eval (e.symm a₀)) :=
    hderiv ▸ hunit.map e.symm.toRingHom
  obtain ⟨a, ha_root, ha_diff⟩ :=
    HenselianLocalRing.is_henselian f' (hf.map _) (e.symm a₀) hmem' hunit'
  refine ⟨e a, ?_, ?_⟩
  · have hf_eq : f'.map e.toRingHom = f := by
      simp [f', Polynomial.map_map]
    have key : f.eval (e a) = e (f'.eval a) := by
      rw [← hf_eq]; exact Polynomial.eval_map_apply (p := f') e.toRingHom a
    rw [Polynomial.IsRoot.def, key, Polynomial.IsRoot.def.mp ha_root, map_zero]
  · rw [IsLocalRing.mem_maximalIdeal] at ha_diff ⊢
    intro hu
    apply ha_diff
    have : a - e.symm a₀ = e.symm (e a - a₀) := by simp
    rw [this]
    exact hu.map e.symm.toRingHom

/-- `IsStrictlyHenselianLocalRing` transfers along a ring isomorphism. -/
theorem IsStrictlyHenselianLocalRing.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsStrictlyHenselianLocalRing R] (e : R ≃+* S) : IsStrictlyHenselianLocalRing S :=
  have : HenselianLocalRing S := .of_ringEquiv e
  ⟨IsSepClosed.of_ringEquiv (IsLocalRing.ResidueField.mapEquiv e)⟩

universe u v

noncomputable section
open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

-- f(X), f'(X)Y - 1
private def idealJ (f : R[X]) : Ideal (MvPolynomial (Fin 2) R) :=
  (span (Set.range
    ![toMvPolynomial (0 : Fin 2) f, (toMvPolynomial (0 : Fin 2) f.derivative) * X 1 - 1]))

private def S : Type u := MvPolynomial (Fin 2) R ⧸ (idealJ f)

private instance : CommRing (S f) := by
  unfold S
  infer_instance

private instance : Algebra R (S f) := by
  unfold S
  infer_instance

private def presentationS : Presentation R (S f) (Fin 2) (Fin 2) := by
  let s : (S f) → (MvPolynomial (Fin 2) R) :=
    Function.surjInv (f := (Ideal.Quotient.mk (idealJ f))) Quotient.mk_surjective
  have hs (x : S f) : Ideal.Quotient.mk _ (s x) = x := by
    rw [Function.surjInv_eq (f := (Ideal.Quotient.mk (idealJ f)))]
  apply Presentation.naive s hs

private def preSubmersivePresentationS : PreSubmersivePresentation R (S f) (Fin 2) (Fin 2) := {
  toPresentation := presentationS f
  map := id
  map_inj _ _ h := h
}

@[simp]
theorem pderiv_toMvPolynomial_eq_zero_of_ne (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    (pderiv i) ((toMvPolynomial j) f) = 0 := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add p q _ _ => simp_all
  | monomial n a _ => simp [Pi.single_eq_of_ne h.symm]

@[simp]
theorem pderiv_toMvPolynomial_eq_toMvPolynomial_pderiv (n : ℕ) (i : Fin n) :
    (pderiv i) ((toMvPolynomial i) f) = (toMvPolynomial i) f.derivative := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add p q _ _ => simp_all
  | monomial n a _ => simp

lemma preSubmersivePresentationS_jacobiMatrix_00 :
    (preSubmersivePresentationS f).jacobiMatrix 0 0 =
    toMvPolynomial (0 : Fin 2) f.derivative := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp [preSubmersivePresentationS, presentationS]

lemma preSubmersivePresentationS_jacobiMatrix_11 :
    (preSubmersivePresentationS f).jacobiMatrix 1 1 =
    toMvPolynomial (0 : Fin 2) f.derivative := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp [preSubmersivePresentationS, presentationS]

lemma preSubmersivePresentationS_jacobiMatrix_01 :
    (preSubmersivePresentationS f).jacobiMatrix 1 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp [preSubmersivePresentationS, presentationS]

private def submersivePresentationS (f : R[X]) : SubmersivePresentation R (S f) (Fin 2) (Fin 2) := {
  toPreSubmersivePresentation := preSubmersivePresentationS f
  jacobian_isUnit := by
    let f' := (mk (idealJ f) (toMvPolynomial (0 : Fin 2) f.derivative))
    have unit_f' : IsUnit f' := by
      apply IsUnit.of_mul_eq_one (mk (idealJ f) (X 1))
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), mk_eq_mk_iff_sub_mem]
      apply Ideal.subset_span
      simp
    have : (preSubmersivePresentationS f).jacobian = f' * f' := by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
      rw [Matrix.det_fin_two]
      have hmap : algebraMap (preSubmersivePresentationS f).Ring (S f) =
          Ideal.Quotient.mk (idealJ f) :=
        rfl
      rw [hmap]
      simp only [Fin.isValue, map_sub, map_mul]
      rw [preSubmersivePresentationS_jacobiMatrix_00]
      rw [preSubmersivePresentationS_jacobiMatrix_11]
      rw [preSubmersivePresentationS_jacobiMatrix_01]
      simp [f']
      rfl
    rw [this]
    simp [unit_f']
}

private instance : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

/-- The standard étale `R`-algebra `R[X, Y] / (f(X), f'(X)Y - 1)` adjoining a simple root of `f`. -/
def Henselian.EtaleRootAlgebra (f : R[X]) : Type u := S f

instance (f : R[X]) : CommRing (Henselian.EtaleRootAlgebra f) :=
  inferInstanceAs (CommRing (S f))

instance (f : R[X]) : Algebra R (Henselian.EtaleRootAlgebra f) :=
  inferInstanceAs (Algebra R (S f))

instance (f : R[X]) : Algebra.Etale R (Henselian.EtaleRootAlgebra f) := by
  have : IsStandardSmoothOfRelativeDimension 0 R (Henselian.EtaleRootAlgebra f) :=
    inferInstanceAs (IsStandardSmoothOfRelativeDimension 0 R (S f))
  infer_instance

/-- The universal simple root of `f` in `Henselian.EtaleRootAlgebra f`. -/
def Henselian.EtaleRootAlgebra.root (f : R[X]) : Henselian.EtaleRootAlgebra f :=
  Ideal.Quotient.mk (idealJ f) (MvPolynomial.X 0)

lemma Henselian.EtaleRootAlgebra.aeval_root (f : R[X]) :
    Polynomial.aeval (Henselian.EtaleRootAlgebra.root f) f = 0 := by
  change Polynomial.aeval (Ideal.Quotient.mk (idealJ f) (MvPolynomial.X 0)) f = 0
  have ht : Ideal.Quotient.mk (idealJ f) (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hthis : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))) f = toMvPolynomial 0 f := rfl
    rw [hthis]
    apply Ideal.subset_span
    simp
  rw [← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply,
    Ideal.Quotient.mkₐ_eq_mk R, ht]

/-- Given any `R`-algebra `B` and an element `b : B` that is a simple root of `f`
(i.e. `aeval b f = 0` and `IsUnit (aeval b f.derivative)`), there is an `R`-algebra map
`Henselian.EtaleRootAlgebra f →ₐ[R] B` sending `root f` to `b`. -/
def Henselian.EtaleRootAlgebra.lift {B : Type*} [CommRing B] [Algebra R B] (f : R[X])
    (b : B) (hroot : Polynomial.aeval b f = 0) (hderiv : IsUnit (Polynomial.aeval b f.derivative)) :
    Henselian.EtaleRootAlgebra f →ₐ[R] B :=
  Ideal.Quotient.liftₐ (idealJ f) (MvPolynomial.aeval ![b, hderiv.unit.inv]) fun a ha ↦ by
    suffices hJ : idealJ f ≤ RingHom.ker (MvPolynomial.aeval ![b, hderiv.unit.inv]).toRingHom from
      hJ ha
    simp only [idealJ, Nat.succ_eq_add_one, Nat.reduceAdd, span_le]
    intro x hx
    simp only [Fin.isValue, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub, map_mul,
        aeval_toMvPolynomial, Matrix.cons_val_zero, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_one]
      exact sub_eq_zero.mpr hderiv.unit.val_inv
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_toMvPolynomial,
        Matrix.cons_val_zero]
      exact hroot

@[simp]
lemma Henselian.EtaleRootAlgebra.lift_root {B : Type*} [CommRing B] [Algebra R B] (f : R[X])
    (b : B) (hroot : Polynomial.aeval b f = 0) (hderiv : IsUnit (Polynomial.aeval b f.derivative)) :
    Henselian.EtaleRootAlgebra.lift f b hroot hderiv (Henselian.EtaleRootAlgebra.root f) = b := by
  change Ideal.Quotient.liftₐ (idealJ f) (MvPolynomial.aeval ![b, hderiv.unit.inv]) _
    (Ideal.Quotient.mk (idealJ f) (MvPolynomial.X 0)) = b
  exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp)

private theorem aeval_zero_of_mem_span {I : Ideal R} {f : R[X]} {a₀ : R}
    (e : Polynomial.eval a₀ f ∈ I)
    (u : IsUnit ((mk I) ((derivative f).eval a₀))) {a : MvPolynomial (Fin 2) R}
    (ha : a ∈ idealJ f) :
    (MvPolynomial.aeval
    ![(mk I) a₀, u.unit.inv]) a = 0 := by
  suffices hJ : idealJ f ≤ RingHom.ker (MvPolynomial.aeval ![(mk I) a₀, u.unit.inv]).toRingHom by
    exact hJ ha
  simp only [idealJ, Nat.succ_eq_add_one, Nat.reduceAdd, span_le]
  intro a ha
  simp only [Fin.isValue, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  symm at ha
  cases ha with
  | inl ha =>
    rw [ha]
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_toMvPolynomial,
      Matrix.cons_val_zero]
    rw [← Ideal.Quotient.algebraMap_eq, Polynomial.aeval_algebraMap_apply,
      Ideal.Quotient.algebraMap_eq]
    simp [Ideal.Quotient.eq_zero_iff_mem, e]
  | inr ha =>
    rw [ha]
    simp only [Fin.isValue, SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub,
      map_mul, aeval_toMvPolynomial, Matrix.cons_val_zero, MvPolynomial.aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one]
    conv =>
      enter [1, 1, 1]
      rw [← Ideal.Quotient.algebraMap_eq, Polynomial.aeval_algebraMap_apply,
        Ideal.Quotient.algebraMap_eq]
    simp

private def g {I : Ideal R} {f : R[X]} {a₀ : R} (e : Polynomial.eval a₀ f ∈ I)
    (u : IsUnit ((Ideal.Quotient.mk I) (Polynomial.eval a₀ (derivative f)))) : S f →ₐ[R] R ⧸ I :=
  Ideal.Quotient.liftₐ (idealJ f)
    (MvPolynomial.aeval ![(mk I) a₀, u.unit.inv])
    (fun _ ↦ aeval_zero_of_mem_span e u)

theorem henselian_if_exists_section (R : Type u)
    [CommRing R] (I : Ideal R) (hI : I ≤ Ring.jacobson R)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.Etale R S] (g : S →ₐ[R] R ⧸ I),
    ∃ σ : S →ₐ[R] R, (Ideal.Quotient.mk I).comp (σ : S →+* R) = g) :
    HenselianRing R I where
  jac := Ideal.jacobson_bot (R := R) ▸ hI
  is_henselian := by
    intro f monic a₀ e u
    obtain ⟨σ, hσ⟩ := h (S f) (g e u)
    use σ (mk _ (X 0))
    constructor
    · rw [IsRoot]
      suffices hs : Polynomial.aeval (mk (idealJ f) (X 0)) f = 0 by
        calc
          _ = aeval (σ ((Ideal.Quotient.mk (idealJ f)) (MvPolynomial.X 0))) f := rfl
          _ = σ (aeval ((Ideal.Quotient.mk (idealJ f)) (MvPolynomial.X 0)) f) :=
                Polynomial.aeval_algHom_apply _ _ _
          _ = 0 := by rw [hs]; simp
      suffices ht : Ideal.Quotient.mk (idealJ f) (Polynomial.aeval (X 0) f) = 0 by
        rw [← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply,
          Ideal.Quotient.mkₐ_eq_mk R, ht]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simp only [idealJ, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.range_cons,
        Matrix.range_empty, Set.union_empty, Set.union_singleton]
      suffices this : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))) f = (toMvPolynomial 0) f by
        rw [this]
        apply Ideal.subset_span
        simp
      rfl
    · suffices hq : (Ideal.Quotient.mk I) (σ ((Ideal.Quotient.mk (idealJ f)) (X 0)) - a₀) = 0 by
        apply Ideal.Quotient.eq_zero_iff_mem.mp hq
      calc
        _ = (Ideal.Quotient.mk I) (σ ((Ideal.Quotient.mk (idealJ f)) (X 0)))
              - (Ideal.Quotient.mk I) a₀ := by simp
        _ = ((Ideal.Quotient.mk I).comp σ.toRingHom) ((Ideal.Quotient.mk (idealJ f)) (X 0))
              - (Ideal.Quotient.mk I) a₀ := by simp
        _ = (g e u).toRingHom ((Ideal.Quotient.mk (idealJ f)) (X 0))
              - (Ideal.Quotient.mk I) a₀ := by simp [hσ]
        _ = 0 := by
          rw [sub_eq_zero, g]
          exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp)
