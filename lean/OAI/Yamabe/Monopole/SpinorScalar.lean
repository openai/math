module
public import OAI.Yamabe.Monopole.SpinorBlocks
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.FinCases

namespace OAI

/-!
# Quaternionic scalars and complex symplectic pairing on Spinor
-/

public noncomputable section
open scoped Quaternion ComplexConjugate

namespace Yamabe.Monopole.Spinor

/-- Signs in the quaternionic structure (output weight indexing). -/
@[expose] def jSign : Weight → ℂ
  | .inl (a,b,c) => - (![1,-1] a) * ![1,-1] b * ![1,-1] c
  | .inr (a,s,_) => - (![1,-1] a) * ![1,-1,1] s

@[simp] theorem jSign_flip (i : Weight) : jSign i.flip = - jSign i := by
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Weight.flip, jSign]

@[simp] theorem conj_jSign (i : Weight) : conj (jSign i) = jSign i := by
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [jSign]

theorem jSign_mul_self (i : Weight) : jSign i * jSign i = 1 := by
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [jSign]

private theorem flip_flip (i : Weight) : i.flip.flip = i := by
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [Weight.flip]

/-- Quaternionic structure. -/
def j : Spinor →L[ℝ] Spinor := by
  refine LinearMap.toContinuousLinearMap
    ⟨⟨fun v => mk (fun i => jSign i * conj (v i.flip)), ?_⟩, ?_⟩
  · intro v w
    ext i : 1
    simp [mul_add]
  · intro r v
    ext i : 1
    simp [mul_left_comm]

@[simp] theorem j_apply (v : Spinor) (i : Weight) : j v i = jSign i * conj (v i.flip) := by
  exact mk_apply _ _

@[simp] theorem j_smul (z : ℂ) (v : Spinor) : j (z • v) = conj z • j v := by
  ext i : 1
  simp [mul_left_comm]

@[simp] theorem j_j (v : Spinor) : j (j v) = -v := by
  ext i : 1
  simp [flip_flip, ← mul_assoc, jSign_mul_self]

@[simp] theorem inner_j_j (v w : Spinor) : inner ℂ (j v) (j w) = inner ℂ w v := by
  rw [inner_eq, inner_eq]
  let e : Weight ≃ Weight := ⟨Weight.flip, Weight.flip, flip_flip, flip_flip⟩
  apply Fintype.sum_equiv e
  intro i
  change _ = conj (w i.flip) * v i.flip
  simp only [j_apply, map_mul, conj_jSign, starRingEnd_self_apply]
  rw [mul_mul_mul_comm, jSign_mul_self, one_mul, mul_comm]

@[simp] theorem real_inner_j_j (v w : Spinor) : inner ℝ (j v) (j w) = inner ℝ v w := by
  rw [real_inner_eq, inner_j_j, ← real_inner_eq, real_inner_comm]

@[simp] theorem norm_j (v : Spinor) : ‖j v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, real_inner_j_j, ← norm_eq_sqrt_real_inner]

@[simp] theorem j_tri (v : Spinor) : j (tri v) = tri (j v) := by
  ext i : 1
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [Weight.flip]

@[simp] theorem j_charged (v : Spinor) : j (charged v) = charged (j v) := by
  ext i : 1
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [Weight.flip]

@[simp] theorem j_plus (v : Spinor) : j (plus v) = minus (j v) := by
  ext i : 1
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · simp [Weight.flip]
  · fin_cases c <;> simp [Weight.flip]

@[simp] theorem j_minus (v : Spinor) : j (minus v) = plus (j v) := by
  ext i : 1
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · simp [Weight.flip]
  · fin_cases c <;> simp [Weight.flip]

/-- Complex symplectic pairing `⟪j _, _⟫`. -/
def omega : Spinor →L[ℂ] Spinor →L[ℂ] ℂ := by
  refine LinearMap.toContinuousLinearMap ⟨⟨fun v => innerSL ℂ (j v), ?_⟩, ?_⟩
  · intro v w; rw [map_add, map_add]
  · intro z v
    ext w
    simp

theorem omega_def (v w : Spinor) : omega v w = inner ℂ (j v) w := by rfl

theorem omega_skew (v w : Spinor) : omega v w = -omega w v := by
  rw [omega_def, omega_def, ← inner_j_j, j_j, inner_neg_right]

@[simp] theorem omega_self (v : Spinor) : omega v v = 0 := by
  have h : 2 * omega v v = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (omega_skew v v)
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

@[simp] theorem omega_j_j (v w : Spinor) :
    omega (j v) (j w) = conj (omega v w) := by
  rw [omega_def, omega_def, inner_j_j, inner_conj_symm]

theorem norm_omega_le (v w : Spinor) : ‖omega v w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [omega_def]
  simpa using norm_inner_le_norm (𝕜 := ℂ) (j v) w

private def ca (q : ℍ) : ℂ := ⟨q.re,q.imI⟩
private def cb (q : ℍ) : ℂ := ⟨q.imJ,q.imK⟩

private theorem ca_mul (p q : ℍ) : ca (p*q) = ca p * ca q - cb p * conj (cb q) := by
  apply Complex.ext <;> simp [ca,cb] <;> ring

private theorem cb_mul (p q : ℍ) : cb (p*q) = ca p * cb q + cb p * conj (ca q) := by
  apply Complex.ext <;> simp [ca,cb] <;> ring

private def left (p : ℍ) : Spinor →L[ℝ] Spinor :=
  ca p • (1 : Spinor →L[ℝ] Spinor) + cb p • j

private theorem left_apply (p : ℍ) (v : Spinor) :
    left p v = ca p • v + cb p • j v := rfl

/-- Left quaternionic scalars, `i` acting by complex scalar multiplication
and `j` by `Spinor.j`. -/
def scalar : ℍ →ₐ[ℝ] Spinor →L[ℝ] Spinor where
  toFun := left
  map_one' := by
    ext v : 1
    simp [left_apply, show ca 1 = 1 from rfl, show cb 1 = 0 from rfl]
  map_zero' := by
    ext v : 1
    simp [left_apply, show ca 0 = 0 from rfl, show cb 0 = 0 from rfl]
  map_mul' p q := by
    ext v : 1
    simp [left_apply, ca_mul, cb_mul, sub_smul, add_smul, smul_add, mul_smul]
    abel
  map_add' p q := by
    ext v : 1
    simp [left_apply, show ca (p+q) = ca p + ca q from rfl,
      show cb (p+q) = cb p + cb q from rfl, add_smul]
    abel
  commutes' r := by
    ext v : 1
    change left r v = r • v
    rw [left_apply, show cb ↑r = 0 from rfl, zero_smul, add_zero]
    rfl

theorem scalar_def (p : ℍ) (v : Spinor) :
    scalar p v = (⟨p.re,p.imI⟩ : ℂ) • v + (⟨p.imJ,p.imK⟩ : ℂ) • j v :=
  left_apply p v

theorem scalar_mul (p q : ℍ) (v : Spinor) : scalar (p*q) v = scalar p (scalar q v) := by
  rw [map_mul]
  rfl

@[simp] theorem scalar_complex (z : ℂ) (v : Spinor) : scalar z v = z • v := by
  rw [scalar_def]
  change z • v + (0 : ℂ) • j v = _
  rw [zero_smul, add_zero]

@[simp] theorem scalar_real (r : ℝ) (v : Spinor) : scalar r v = r • v := by
  rw [← Quaternion.coeComplex_coe, scalar_complex]
  rfl

theorem scalar_j (v : Spinor) : scalar ⟨0,0,1,0⟩ v = j v := by
  rw [scalar_def]
  change (0 : ℂ) • v + (1 : ℂ) • j v = _
  simp

@[simp] theorem scalar_tri (p : ℍ) (v : Spinor) :
    scalar p (tri v) = tri (scalar p v) := by simp [scalar_def]

@[simp] theorem scalar_charged (p : ℍ) (v : Spinor) :
    scalar p (charged v) = charged (scalar p v) := by simp [scalar_def]

theorem inner_scalar (p : ℍ) (v w : Spinor) :
    inner ℝ (scalar p v) w = inner ℝ v (scalar (star p) w) := by
  rw [real_inner_eq, real_inner_eq]
  change (inner ℂ (left p v) w).re = (inner ℂ v (left (star p) w)).re
  simp only [left_apply, show ca (star p) = conj (ca p) by apply Complex.ext <;> simp [ca],
    show cb (star p) = -cb p from rfl,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [← omega_def, omega_skew, omega_def, ← inner_conj_symm (j w)]
  simp only [Complex.add_re, add_right_inj, mul_neg, neg_mul, Complex.neg_re]
  rw [← Complex.conj_re, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]

@[simp] theorem inner_scalar_scalar (p : ℍ) (v w : Spinor) :
    inner ℝ (scalar p v) (scalar p w) = ‖p‖ ^ 2 * inner ℝ v w := by
  rw [inner_scalar, ← scalar_mul, Quaternion.star_mul_self, scalar_real, real_inner_smul_right,
    Quaternion.normSq_eq_norm_mul_self, sq]

@[simp] theorem norm_scalar (p : ℍ) (v : Spinor) : ‖scalar p v‖ = ‖p‖ * ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_scalar_scalar, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← norm_eq_sqrt_real_inner]

end Yamabe.Monopole.Spinor

end

end OAI
