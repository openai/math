module

public import OAI.NumberTheory.RankCircuits.SPD.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Module

/-!
# Lines and squared distance formula on SPD

We construct simultaneous log coordinates `flat g a`, `flat g b` for a pair by two
applications of the spectral theorem. Linear interpolation in these coordinates and the
squared Euclidean distance formula are independent of the choice, via intertwining. We
call the latter `dsq` and don't at this point require metric properties (triangle).
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_pos (p : SPD n) : 0 < p.mat.det := p.posDef.det_pos

theorem spectral (p : SPD n) :
    ∃ (g : GL n ℝ) (a : n → ℝ), (1 : SPD n) = flat g 0 ∧ p = flat g a := by
  let h := p.posDef.isHermitian
  let U : GL n ℝ := Unitary.toUnits h.eigenvectorUnitary
  let a := fun i => Real.log (h.eigenvalues i)
  refine ⟨star U, a, gl_injective ?_, gl_injective ?_⟩
  · rw [flat_zero, gl_pull, star_star, gl_one, mul_one]
    change 1 = U * U⁻¹
    rw [mul_inv_cancel]
  · have e : (fun i => Real.exp (a i)) = h.eigenvalues :=
      funext fun i => Real.exp_log (p.posDef.eigenvalues_pos i)
    rw [flat, gl_pull, star_star]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_gl, val_gl, mat_diagE, e]
    have hh := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh

theorem exists_pull_one (p : SPD n) : ∃ g, p = (1 : SPD n).pull g := by
  obtain ⟨g,a,-,e⟩ := spectral p
  refine ⟨(diagE ((1/2 : ℝ) • a)).gl * g, ?_⟩
  rw [← flat_zero, flat_shift, add_zero, e]

theorem exists_flat_zero (p q : SPD n) :
    ∃ (g : GL n ℝ) (b : n → ℝ), p = flat g 0 ∧ q = flat g b := by
  obtain ⟨k, rfl⟩ := exists_pull_one p
  obtain ⟨g,b,e,h⟩ := spectral (q.pull k⁻¹)
  exact ⟨g*k, b, by rw [e, pull_flat], by rw [← pull_flat, ← h, inv_pull_cancel]⟩

theorem exists_flat (p q : SPD n) :
    ∃ (g : GL n ℝ) (a b : n → ℝ), p = flat g a ∧ q = flat g b := by
  obtain ⟨g,b,h⟩ := exists_flat_zero p q
  exact ⟨g,0,b,h⟩

/-! ## Relative endomorphisms in simultaneous coordinates -/

@[expose] def flatOp (g : GL n ℝ) (v : n → ℝ) : Matrix n n ℝ :=
  g⁻¹.val * diagonal v * g.val

theorem trace_flatOp (g : GL n ℝ) (v : n → ℝ) :
    (flatOp g v).trace = ∑ i, v i := by
  rw [flatOp, trace_mul_cycle, Units.mul_inv, one_mul, trace_diagonal]

theorem mul_flatOp (g : GL n ℝ) (v w : n → ℝ) :
    flatOp g v * flatOp g w = flatOp g (fun i => v i * w i) := by
  simp only [flatOp, Matrix.mul_assoc]
  rw [Units.mul_inv_cancel_left, ← Matrix.mul_assoc (diagonal v), diagonal_mul_diagonal]

@[expose] def ratio (p q : SPD n) := p.mat⁻¹ * q.mat

theorem ratio_eq (p q : SPD n) : ratio p q = (p.gl⁻¹ * q.gl).val := by
  rw [ratio, Units.val_mul, GeneralLinearGroup.coe_inv, val_gl, val_gl]

theorem ratio_inj (p : SPD n) : Function.Injective (ratio p) := by
  intro x y h
  rw [ratio_eq, ratio_eq] at h
  exact gl_injective (mul_left_cancel (Units.ext h))

theorem ratio_flat (g : GL n ℝ) (a b : n → ℝ) :
    ratio (flat g a) (flat g b) = flatOp g (fun i => Real.exp (b i - a i)) := by
  rw [ratio_eq]
  have e :
      (flat g a).gl⁻¹ * (flat g b).gl = g⁻¹ * (diagE (b - a)).gl * g := by
    rw [show b-a = -a+b from by rw [sub_eq_add_neg, add_comm],
      gl_diagE_add, ← inv_diagE, gl_inv]
    simp [flat, gl_pull, mul_assoc]
  rw [e, Units.val_mul, Units.val_mul, val_gl, mat_diagE]; rfl

private theorem changeBasis_iff (g h : GL n ℝ) (v w : n → ℝ) :
    flatOp g v = flatOp h w ↔ ∀ i j, (g.val * h⁻¹.val) i j ≠ 0 → v i = w j := by
  let M := g.val * h⁻¹.val
  have e : flatOp g v = flatOp h w ↔ diagonal v * M = M * diagonal w := by
    unfold M flatOp
    constructor
    · intro e
      have e' := congr(g.val * $e * h⁻¹.val)
      simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using e'
    · intro e
      have e' := congr(g⁻¹.val * $e * h.val)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using e'
  rw [e, ← Matrix.ext_iff]
  simp only [diagonal_mul, mul_diagonal]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change v i * M i j = M i j * w j ↔ (M i j ≠ 0 → _)
  by_cases z : M i j = 0
  · simp [z]
  · rw [mul_comm, mul_right_inj' z]
    simp [z]

private theorem flatOp_consistent {g h : GL n ℝ} {a b c d : n → ℝ}
    (hp : flat g a = flat h c) (hq : flat g b = flat h d) (f : ℝ → ℝ) :
    flatOp g (fun i => f (b i - a i)) = flatOp h (fun i => f (d i - c i)) := by
  have e := congr(ratio $hp $hq)
  rw [ratio_flat, ratio_flat, changeBasis_iff] at e
  rw [changeBasis_iff]
  exact fun i j z => congrArg f (Real.exp_injective (e i j z))

private theorem exists_relative (p q : SPD n) (f : ℝ → ℝ) :
    ∃ A : Matrix n n ℝ, ∀ g a b, p = flat g a → q = flat g b →
      A = flatOp g (fun i => f (b i - a i)) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  exact ⟨_, fun _ _ _ hp hq => flatOp_consistent hp hq f⟩

/-- Spectral multiplier by a function of log of the relative eigenvalue. -/
def relative (p q : SPD n) (f : ℝ → ℝ) : Matrix n n ℝ :=
  (exists_relative p q f).choose

theorem relative_flat (g : GL n ℝ) (a b : n → ℝ) (f : ℝ → ℝ) :
    (flat g a).relative (flat g b) f = flatOp g (fun i => f (b i - a i)) :=
  (exists_relative _ _ f).choose_spec g a b rfl rfl

/-- Sum of squares of relative log coordinates. -/
def dsq (p q : SPD n) : ℝ := (p.relative q (· ^ 2)).trace

theorem dsq_flat (g : GL n ℝ) (a b : n → ℝ) :
    (flat g a).dsq (flat g b) = ∑ i, (b i - a i) ^ 2 := by
  rw [dsq, relative_flat, trace_flatOp]

private theorem chord_aux (g : GL n ℝ) (a b : n → ℝ) (t : ℝ) :
    (flat g a).ratio (flat g ((1-t) • a + t • b)) =
      (flat g a).relative (flat g b) (fun z => Real.exp (t*z)) := by
  rw [ratio_flat, relative_flat]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf

private theorem exists_chord (p q : SPD n) (t : ℝ) :
    ∃ r : SPD n, p.ratio r = p.relative q (fun z => Real.exp (t * z)) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  exact ⟨_, chord_aux ..⟩

/-- Full line at parameter `t`; `p` at 0, `q` at 1. -/
def chord (p q : SPD n) (t : ℝ) : SPD n := (exists_chord p q t).choose

theorem ratio_chord (p q : SPD n) (t : ℝ) :
    p.ratio (p.chord q t) = p.relative q (fun z => Real.exp (t * z)) :=
  (exists_chord p q t).choose_spec

theorem chord_flat (g : GL n ℝ) (a b : n → ℝ) (t : ℝ) :
    (flat g a).chord (flat g b) t = flat g ((1-t) • a + t • b) :=
  ratio_inj _ ((ratio_chord ..).trans (chord_aux ..).symm)

/-! ## Formulas -/

theorem chord_diagE (a b : n → ℝ) (t : ℝ) :
    (diagE a).chord (diagE b) t = diagE ((1-t) • a + t • b) := by
  simpa using chord_flat 1 a b t

theorem dsq_diagE (a b : n → ℝ) :
    (diagE a).dsq (diagE b) = ∑ i, (b i - a i) ^ 2 := by
  simpa using dsq_flat 1 a b

variable (p q : SPD n)

@[simp] theorem chord_zero : p.chord q 0 = p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]

@[simp] theorem chord_one : p.chord q 1 = q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]

@[simp] theorem chord_self (t : ℝ) : p.chord p t = p := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [chord_flat]

theorem chord_comm (t : ℝ) : p.chord q t = q.chord p (1-t) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat, add_comm]

theorem chord_chord (s t u : ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [chord_flat]
  congr 1
  module

theorem pull_chord (t : ℝ) (h : GL n ℝ) :
    (p.chord q t).pull h = (p.pull h).chord (q.pull h) t := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, chord_flat]

theorem inv_chord (t : ℝ) : (p.chord q t)⁻¹ = p⁻¹.chord q⁻¹ t := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [inv_flat, chord_flat]
  congr 1
  module

theorem chord_scale (r s t : ℝ) :
    (p.scale r).chord (q.scale s) t = (p.chord q t).scale ((1-t)*r+t*s) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [chord_flat, scale_flat]
  congr 1
  ext
  simp
  ring

@[simp] theorem dsq_self : p.dsq p = 0 := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [dsq_flat]

theorem dsq_nonneg : 0 ≤ p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dsq_comm : p.dsq q = q.dsq p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat, dsq_flat]
  exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by
  constructor
  · obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
    rw [dsq_flat, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp
    intro h
    have : b = a := funext fun i => sub_eq_zero.mp (h i)
    rw [this]
  · rintro rfl; simp

theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [chord_flat, chord_flat, dsq_flat, dsq_flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_pow]
  congr 1
  ring

theorem dsq_chord_right (t : ℝ) : p.dsq (p.chord q t) = t^2 * p.dsq q := by
  simpa using p.dsq_chord q 0 t

theorem dsq_pull (h : GL n ℝ) : (p.pull h).dsq (q.pull h) = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, dsq_flat]

theorem dsq_inv : p⁻¹.dsq q⁻¹ = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [inv_flat, dsq_flat]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Log determinant -/

@[expose] def logdet : ℝ := Real.log p.mat.det

theorem exp_logdet : Real.exp p.logdet = p.mat.det := Real.exp_log p.det_pos

@[simp] theorem logdet_one : (1 : SPD n).logdet = 0 := by simp [logdet]

theorem logdet_inv : p⁻¹.logdet = -p.logdet := by
  simp [logdet, mat_inv, Real.log_inv]

theorem logdet_pull (g : GL n ℝ) :
    (p.pull g).logdet = 2 * Real.log g.val.det + p.logdet := by
  rw [logdet, logdet, mat_pull, det_mul, det_mul, det_transpose]
  have d := GeneralLinearGroup.det_ne_zero g
  rw [Real.log_mul (mul_ne_zero d p.det_pos.ne') d, Real.log_mul d p.det_pos.ne']
  ring

theorem logdet_diagE (a : n → ℝ) : (diagE a).logdet = ∑ i, a i := by
  rw [logdet, mat_diagE, det_diagonal, ← Real.exp_sum, Real.log_exp]

theorem logdet_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a).logdet = 2 * Real.log g.val.det + ∑ i, a i := by
  rw [flat, logdet_pull, logdet_diagE]

theorem logdet_scale (r : ℝ) :
    (p.scale r).logdet = Fintype.card n * r + p.logdet := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [scale_flat, logdet_flat, add_comm]

theorem logdet_chord (t : ℝ) :
    (p.chord q t).logdet = (1-t)*p.logdet+t*q.logdet := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [chord_flat, logdet_flat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem dsq_scale (r s : ℝ) :
    (p.scale r).dsq (q.scale s) = p.dsq q + 2 * (s-r) * (q.logdet - p.logdet)
      + Fintype.card n * (s-r)^2 := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [scale_flat, scale_flat, dsq_flat, dsq_flat, logdet_flat, logdet_flat,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show Fintype.card n * (s-r)^2 = ∑ _i : n, (s-r)^2 by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end OAI.NumberTheory.RankCircuits.SPD
