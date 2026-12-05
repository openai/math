module

public import OAI.Yamabe.E4.Quaternion
public import OAI.Yamabe.Monopole.SpinorScalar

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-! The Clifford symbol in positive and negative chirality of the coupled Dirac operator.
Both matter spaces are identified with `Spinor` in local frames. Our quaternion basis
is `1,i,j,ji`; in particular the symbol acts by left multiplication. The symbol
from negative to positive spinors is the negative adjoint. -/

open scoped Quaternion RealInnerProductSpace

section Trace

variable {ι ι' E F G : Type*} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Contraction of a symbol with first-order data. -/
def symbolTrace (e : OrthonormalBasis ι ℝ E) (s : E →L[ℝ] F →L[ℝ] G) :
    (E →L[ℝ] F) →L[ℝ] G :=
  ∑ i, (s (e i)).comp (ContinuousLinearMap.apply ℝ F (e i))

theorem symbolTrace_apply (e : OrthonormalBasis ι ℝ E)
    (s : E →L[ℝ] F →L[ℝ] G) (p : E →L[ℝ] F) :
    symbolTrace e s p = ∑ i, s (e i) (p (e i)) := by
  simp [symbolTrace]

theorem symbolTrace_smulRight (e : OrthonormalBasis ι ℝ E)
    (s : E →L[ℝ] F →L[ℝ] G) (x : E) (v : F) :
    symbolTrace e s ((innerSL ℝ x).smulRight v) = s x v := by
  conv => rhs; rw [← e.sum_repr' x]
  simp [symbolTrace_apply, real_inner_comm _ x]

theorem symbolTrace_basis (e : OrthonormalBasis ι ℝ E)
    (s : E →L[ℝ] F →L[ℝ] G) (p : E →L[ℝ] F)
    (b : OrthonormalBasis ι' ℝ E) :
    symbolTrace e s p = ∑ i, s (b i) (p (b i)) := by
  have hp : p = ∑ i, (innerSL ℝ (b i)).smulRight (p (b i)) := by
    ext x
    conv => lhs; rw [← b.sum_repr' x]
    simp
  nth_rw 1 [hp]
  simp only [map_sum, symbolTrace_smulRight]

end Trace

namespace Spinor

variable (x y : E4) (v w : Spinor)

/-- Clifford multiplication from positive to negative. -/
@[no_expose] def cliff : E4 →L[ℝ] Spinor →L[ℝ] Spinor :=
  scalar.toLinearMap.toContinuousLinearMap.comp
    E4.quat.toContinuousLinearEquiv.toContinuousLinearMap

/-- Clifford multiplication from negative to positive. -/
@[no_expose] def cliff' : E4 →L[ℝ] Spinor →L[ℝ] Spinor :=
  let c : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
    ⟨⟨star, star_add⟩, Quaternion.star_smul⟩;
  -(scalar.toLinearMap.toContinuousLinearMap.comp (c.comp
    E4.quat.toContinuousLinearEquiv.toContinuousLinearMap))

theorem cliff_apply : cliff x v = scalar (E4.quat x) v := by rfl

theorem cliff'_apply : cliff' x v = -scalar (star (E4.quat x)) v := by rfl

@[simp] theorem norm_cliff : ‖cliff x v‖ = ‖x‖ * ‖v‖ := by simp [cliff_apply]
@[simp] theorem norm_cliff' : ‖cliff' x v‖ = ‖x‖ * ‖v‖ := by simp [cliff'_apply]

theorem inner_cliff : ⟪cliff x v, w⟫ = -⟪v, cliff' x w⟫ := by
  rw [cliff_apply, cliff'_apply, inner_neg_right, neg_neg, inner_scalar]

theorem inner_cliff' : ⟪cliff' x v, w⟫ = -⟪v, cliff x w⟫ := by
  rw [cliff'_apply, inner_neg_left, inner_scalar, star_star, cliff_apply]

@[simp] theorem cliff'_cliff : cliff' x (cliff x v) = -(‖x‖^2 • v) := by
  rw [cliff'_apply, cliff_apply, ← scalar_mul, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, LinearIsometryEquiv.norm_map, sq, scalar_real]

@[simp] theorem cliff_cliff' : cliff x (cliff' x v) = -(‖x‖^2 • v) := by
  rw [cliff_apply, cliff'_apply, map_neg, ← scalar_mul, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, LinearIsometryEquiv.norm_map, sq, scalar_real]

theorem cliff'_cliff_add :
    cliff' x (cliff y v) + cliff' y (cliff x v) = (-2 * ⟪x, y⟫) • v := by
  have h := cliff'_cliff (x+y) v
  simp only [norm_add_sq_real, map_add, _root_.add_apply, cliff'_cliff,
    add_smul] at h
  rw [neg_mul, neg_smul]
  linear_combination (norm := abel) h

theorem cliff_cliff'_add :
    cliff x (cliff' y v) + cliff y (cliff' x v) = (-2 * ⟪x, y⟫) • v := by
  have h := cliff_cliff' (x+y) v
  simp only [norm_add_sq_real, map_add, _root_.add_apply, cliff_cliff',
    add_smul] at h
  rw [neg_mul, neg_smul]
  linear_combination (norm := abel) h

theorem cliff_zero : cliff (E4.basis 0) v = v := by
  have q : E4.quat (E4.basis 0) = 1 := by ext <;> simp
  rw [cliff_apply, q, map_one]
  rfl

theorem cliff_one : cliff (E4.basis 1) v = Complex.I • v := by
  have q : E4.quat (E4.basis 1) = (Complex.I : ℍ) := by ext <;> simp
  rw [cliff_apply, q, scalar_complex]

theorem cliff_two : cliff (E4.basis 2) v = j v := by
  have q : E4.quat (E4.basis 2) = ⟨0,0,1,0⟩ := by ext <;> simp
  rw [cliff_apply, q, scalar_j]

theorem cliff_three : cliff (E4.basis 3) v = -(Complex.I • j v) := by
  have q : E4.quat (E4.basis 3) = -((Complex.I : ℍ) * ⟨0,0,1,0⟩) := by ext <;> simp
  rw [cliff_apply, q, map_neg, _root_.neg_apply, scalar_mul, scalar_complex, scalar_j]

theorem cliff'_zero : cliff' (E4.basis 0) v = -v := by
  simpa only [cliff_zero, E4.basis.orthonormal.norm_eq_one, one_pow, one_smul]
    using cliff'_cliff (E4.basis 0) v

theorem cliff'_succ (i : Fin 3) :
    cliff' (E4.basis i.succ) v = cliff (E4.basis i.succ) v := by
  have q : star (E4.quat (E4.basis i.succ)) = -E4.quat (E4.basis i.succ) := by
    ext <;> simp [Ne.symm (Fin.succ_ne_zero i)]
  rw [cliff'_apply, q, map_neg, _root_.neg_apply, neg_neg, cliff_apply]

@[simp] theorem cliff_tri : cliff x (tri v) = tri (cliff x v) := by simp [cliff_apply]
@[simp] theorem cliff_charged : cliff x (charged v) = charged (cliff x v) := by simp [cliff_apply]

/-- Trace of a 1-form against Clifford multiplication. -/
def «trace» : (E4 →L[ℝ] Spinor) →L[ℝ] Spinor := symbolTrace E4.basis cliff

theorem trace_basis {ι : Type*} [Fintype ι] (P : E4 →L[ℝ] Spinor)
    (b : OrthonormalBasis ι ℝ E4) :
    «trace» P = ∑ i, cliff (b i) (P (b i)) :=
  symbolTrace_basis _ _ _ _

theorem trace_apply (P : E4 →L[ℝ] Spinor) :
    «trace» P = ∑ i, cliff (E4.basis i) (P (E4.basis i)) := trace_basis ..

@[simp] theorem trace_smulRight :
    «trace» ((innerSL ℝ x).smulRight v) = cliff x v :=
  symbolTrace_smulRight ..

@[simp] theorem cliff'_tri : cliff' x (tri v) = tri (cliff' x v) := by simp [cliff'_apply]
@[simp] theorem cliff'_charged : cliff' x (charged v) = charged (cliff' x v) := by simp [cliff'_apply]

/-- Trace of a 1-form against Clifford multiplication. -/
def «trace'» : (E4 →L[ℝ] Spinor) →L[ℝ] Spinor := symbolTrace E4.basis cliff'

theorem trace'_basis {ι : Type*} [Fintype ι] (P : E4 →L[ℝ] Spinor)
    (b : OrthonormalBasis ι ℝ E4) :
    «trace'» P = ∑ i, cliff' (b i) (P (b i)) :=
  symbolTrace_basis _ _ _ _

theorem trace'_apply (P : E4 →L[ℝ] Spinor) :
    «trace'» P = ∑ i, cliff' (E4.basis i) (P (E4.basis i)) := trace'_basis ..

@[simp] theorem trace'_smulRight :
    «trace'» ((innerSL ℝ x).smulRight v) = cliff' x v :=
  symbolTrace_smulRight ..

end Spinor

end Yamabe.Monopole

end

end

end OAI
