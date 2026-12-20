module

public import OAI.NumberTheory.RankCircuits.SPD.Chord
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The SPD distance is a metric

Proof via contraction of the matrix log. First bound the squared Frobenius norm of a
difference of logs by `defect`, the trace of the product of the difference of matrices
and the reversed difference of inverses. Use mixed eigen-coordinates to write both as
sums on pairs of indices, reducing to a scalar inequality. This estimate is sharp
infinitesimally; conclude by chord bisection.

Includes the strong convexity (CAT) inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius
open Real (exp)
variable (p q : SPD n)

instance : Dist (SPD n) := ⟨fun p q => √(p.dsq q)⟩

theorem dist_eq : dist p q = √(p.dsq q) := rfl

theorem dist_sq : dist p q ^ 2 = p.dsq q := Real.sq_sqrt (p.dsq_nonneg _)

theorem dist_pull (g : GL n ℝ) : dist (p.pull g) (q.pull g) = dist p q := by
  simp [dist_eq, dsq_pull]

theorem dist_inv : dist p⁻¹ q⁻¹ = dist p q := by simp [dist_eq, dsq_inv]

theorem dist_chord (s t : ℝ) :
    dist (p.chord q s) (p.chord q t) = |t-s| * dist p q := by
  rw [dist_eq, dist_eq, dsq_chord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem dist_chord_right (t : ℝ) : dist p (p.chord q t) = |t| * dist p q := by
  simpa using p.dist_chord q 0 t

theorem coord_le_dist (g : GL n ℝ) (a b : n → ℝ) (i : n) :
    |b i - a i| ≤ dist (flat g a) (flat g b) := by
  rw [dist_eq, dsq_flat, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => (b j - a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-! ## Defect -/

def defect : ℝ := ((q.mat⁻¹ - p.mat⁻¹) * (p.mat - q.mat)).trace

@[simp] theorem inv_mul_mat : p.mat⁻¹ * p.mat = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.inv_mul]

@[simp] theorem mat_mul_inv : p.mat * p.mat⁻¹ = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.mul_inv]

theorem defect_trace :
    p.defect q = (p.ratio q).trace + (q.ratio p).trace - 2 * Fintype.card n := by
  simp [defect, sub_mul, mul_sub, ratio]; ring

theorem defect_quadratic :
    p.defect q = (p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ * (p.mat - q.mat)).trace := by
  have e : p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ = q.mat⁻¹ - p.mat⁻¹ := by
    rw [mul_sub, inv_mul_mat, sub_mul, mul_assoc, mat_mul_inv, mul_one, one_mul]
  rw [e]; rfl

theorem defect_flat (g : GL n ℝ) (a b : n → ℝ) :
    (flat g a).defect (flat g b) =
      ∑ i, (exp (b i - a i) + exp (-(b i - a i)) - 2) := by
  simp [defect_trace, ratio_flat, trace_flatOp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_comm]

private theorem exp_bounds (x : ℝ) :
    x^2 ≤ exp x + exp (-x) - 2 ∧ exp x + exp (-x) - 2 ≤ exp |x| * x^2 := by
  wlog hx : 0 ≤ x
  · simpa [add_comm] using this (-x) (by linarith)
  constructor
  · have h := Real.self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
    rw [Real.sinh_eq] at h
    calc x^2
      _ ≤ (exp (x/2) - exp (-(x/2)))^2 := pow_le_pow_left₀ hx (by linarith) 2
      _ = _ := by rw [sub_sq, mul_assoc]; simp only [sq, ← Real.exp_add]; ring_nf; simp; ring
  · rw [abs_of_nonneg hx]
    calc
      _ = exp x * (1 - exp (-x))^2 := by
        rw [sub_sq, sq, sq]
        simp only [mul_add, mul_sub, mul_one]
        have e : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (2 - exp (-x)) * e
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply pow_le_pow_left₀
        · simp [hx]
        · linarith [Real.add_one_le_exp (-x)]

theorem dsq_le_defect : p.dsq q ≤ p.defect q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat, defect_flat]
  exact Finset.sum_le_sum fun _ _ => (exp_bounds _).1

theorem defect_le : p.defect q ≤ exp (dist p q) * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [defect_flat, dsq_flat, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (exp_bounds _).2.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (coord_le_dist g a b i)) (sq_nonneg _))

theorem defect_pull (h : GL n ℝ) : (p.pull h).defect (q.pull h) = p.defect q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, defect_flat]

/-! ## Spectral functions at the identity -/

def specFn (f : ℝ → ℝ) : Matrix n n ℝ := (1 : SPD n).relative p f

theorem specFn_flat {g : GL n ℝ} (hg : 1 = flat g 0) (a : n → ℝ) (f : ℝ → ℝ) :
    (flat g a).specFn f = flatOp g (fun i => f (a i)) := by
  simp [specFn, hg, relative_flat]

theorem orth_of_flat {g : GL n ℝ} (hg : 1 = flat g 0) : g.valᵀ = g⁻¹.val := by
  have e := congr(gl $hg)
  rw [flat_zero, gl_pull, gl_one, mul_one] at e
  rw [← val_star, show star g = g⁻¹ from by rw [eq_inv_iff_mul_eq_one]; exact e.symm]

theorem transpose_specFn (f : ℝ → ℝ) : (p.specFn f)ᵀ = p.specFn f := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  simp [specFn_flat h, flatOp, ← orth_of_flat h, mul_assoc]

theorem specFn_exp : p.specFn exp = p.mat := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, flatOp, flat, mat_pull, orth_of_flat h, mat_diagE]

theorem specFn_negExp :
    p.specFn (fun x => -exp (-x)) = -p.mat⁻¹ := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  have e := ratio_flat g a 0
  rw [← h, ratio, mat_one, mul_one] at e
  rw [specFn_flat h, e]
  simp only [Pi.zero_apply, zero_sub, flatOp]
  rw [← diagonal_neg, mul_neg, neg_mul]

private theorem trace_cross (A B : Matrix n n ℝ) (g h : GL n ℝ) :
    (A * B).trace =
      ((g.val * A * h⁻¹.val) * (h.val * B * g⁻¹.val)).trace := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc A, ← mul_assoc, trace_mul_cycle _ _ g⁻¹.val, Units.inv_mul, one_mul]

private theorem cross_coord (g h : GL n ℝ) (v w : n → ℝ) (i j : n) :
    (g.val * (flatOp g v - flatOp h w) * h⁻¹.val) i j =
      (v i - w j) * (g.val * h⁻¹.val) i j := by
  simp only [flatOp, mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  rw [← mul_assoc _ _ (diagonal w), Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem overlap {g h : GL n ℝ} (hg : 1 = flat g 0) (hh : 1 = flat h 0)
    (a b : n → ℝ) (f k : ℝ → ℝ) :
    (((flat g a).specFn f - (flat h b).specFn f) *
      ((flat g a).specFn k - (flat h b).specFn k)).trace =
    ∑ i, ∑ j, ((f (a i)-f (b j)) * (k (a i)-k (b j))) * (g.val * h⁻¹.val) i j ^ 2 := by
  let A := (flat g a).specFn k - (flat h b).specFn k
  have sym : Aᵀ = A := by simp [A, transpose_specFn]
  have e : h.val * A * g⁻¹.val = (g.val * A * h⁻¹.val)ᵀ := by
    rw [transpose_mul, transpose_mul, sym, ← orth_of_flat hh, transpose_transpose,
      orth_of_flat hg, mul_assoc]
  unfold A at e
  rw [trace_cross _ _ g h, e]
  simp only [specFn_flat hg, specFn_flat hh]
  unfold trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_apply, cross_coord, cross_coord]
  ring

omit [DecidableEq n] in
theorem frob_sq {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

omit [DecidableEq n] in
theorem frob_sq_trace {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = (A * Aᵀ).trace := by
  rw [frob_sq]
  simp [trace, Matrix.mul_apply, sq]

def logm : Matrix n n ℝ := p.specFn id

theorem norm_logm : ‖p.logm‖ = dist 1 p := by
  rw [dist_eq, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [logm, frob_sq_trace, transpose_specFn]
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, mul_flatOp, trace_flatOp, h, dsq_flat]
  simp [sq]

private theorem scalar_step (x y : ℝ) :
    (x-y)*(x-y) ≤ (-exp (-x) - -exp (-y)) * (exp x - exp y) := by
  rw [← sq]
  apply (exp_bounds (x-y)).1.trans
  apply le_of_eq
  rw [mul_sub, sub_mul, sub_mul]
  simp only [neg_mul, ← Real.exp_add]; ring_nf; simp; ring

theorem logm_le_defect : ‖p.logm - q.logm‖^2 ≤ p.defect q := by
  have e : q.mat⁻¹ - p.mat⁻¹ = p.specFn (fun x => -exp (-x)) - q.specFn (fun x => -exp (-x)) := by
    rw [specFn_negExp, specFn_negExp]; abel
  rw [frob_sq_trace, transpose_sub, logm, logm, transpose_specFn, transpose_specFn,
    defect, e, ← specFn_exp, ← specFn_exp]
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  obtain ⟨h,b,hh,rfl⟩ := spectral q
  rw [overlap hg hh, overlap hg hh]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_step ..) (sq_nonneg _)

/-- Improve an exponential-loss bound along geodesics by repeated bisection. -/
theorem sharpen_dist_bound {F : SPD n → SPD n → ℝ}
    (triangle : ∀ x y z, F x z ≤ F x y + F y z) (c : ℝ)
    (bound : ∀ x y, F x y ≤ exp (dist x y * c) * dist x y) :
    F p q ≤ dist p q := by
  have step : ∀ (n : ℕ) x y, F x y ≤ exp (dist x y * c / 2^n) * dist x y := by
    intro n
    induction n with
    | zero => simpa using bound
    | succ n ih =>
      intro x y
      let z := x.chord y (1/2)
      apply (triangle x z y).trans
      apply (add_le_add (ih x z) (ih z y)).trans
      have hx : dist x z = dist x y / 2 := by
        dsimp [z]
        rw [dist_chord_right, abs_of_pos (by norm_num)]; ring
      have hy : dist z y = dist x y / 2 := by
        have e := dist_chord x y (1/2) 1
        rw [chord_one, abs_of_pos (by norm_num)] at e
        exact e.trans (by ring)
      rw [hx, hy, pow_succ, show dist x y / 2 * c / 2^n = dist x y * c / (2^n*2) by ring]
      exact le_of_eq (by ring)
  have lim : Tendsto (fun k : ℕ => exp (dist p q * c / 2^k) * dist p q) atTop (𝓝 (dist p q)) := by
    have l : Tendsto (fun k : ℕ => dist p q * c / 2^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa using (Real.continuous_exp.tendsto 0 |>.comp l).mul_const (dist p q)
  exact ge_of_tendsto' lim (fun k => step k p q)

theorem norm_logm_sub_le : ‖p.logm - q.logm‖ ≤ dist p q := by
  refine sharpen_dist_bound p q (F := fun x y => ‖x.logm - y.logm‖)
    (fun _ _ _ => norm_sub_le_norm_sub_add_norm_sub ..) (1/2) ?_
  intro x y
  have d : 0 ≤ dist x y := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le d)
  rw [mul_pow, dist_sq, sq (exp _), ← Real.exp_add, show dist x y * (1/2) + _ = dist x y by ring]
  exact (x.logm_le_defect y).trans (x.defect_le y)

theorem triangle (r : SPD n) :
    dist p r ≤ dist p q + dist q r := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← dist_pull _ _ g⁻¹, ← dist_pull _ q g⁻¹, ← dist_pull q r g⁻¹, pull_inv_cancel,
    ← norm_logm, ← norm_logm]
  generalize q.pull g⁻¹ = x
  generalize r.pull g⁻¹ = y
  calc
    _ ≤ ‖x.logm‖ + ‖x.logm - y.logm‖ := by
      simpa using norm_sub_le x.logm (x.logm - y.logm)
    _ ≤ _ := by gcongr; exact norm_logm_sub_le ..

instance : MetricSpace (SPD n) where
  dist_self p := by simp [dist_eq]
  dist_comm p q := by rw [dist_eq, dist_eq, dsq_comm]
  dist_triangle := triangle
  eq_of_dist_eq_zero {p q} h := by rwa [dist_eq, Real.sqrt_eq_zero (dsq_nonneg ..), dsq_eq_zero] at h

theorem lipschitz_logm : LipschitzWith 1 (logm (n := n)) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    simpa [dist_eq_norm] using norm_logm_sub_le p q

/-! ## Diagonal support and CAT -/

theorem logm_diagE (a : n → ℝ) : (diagE a).logm = diagonal a := by
  rw [logm, ← flat_one, specFn_flat (by simp)]
  simp [flatOp]

theorem transpose_logm : p.logmᵀ = p.logm := transpose_specFn ..

theorem diagonal_support (a : n → ℝ) :
    (1 : SPD n).dsq p + a ⬝ᵥ a - 2 * (a ⬝ᵥ p.logm.diag) ≤ (diagE a).dsq p := by
  calc
    _ = ‖(diagE a).logm - p.logm‖^2 := by
      rw [logm_diagE, frob_sq_trace, transpose_sub, transpose_logm,
        ← dist_sq, ← norm_logm, frob_sq_trace, transpose_logm,
        diagonal_transpose, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub]
      simp [trace, dotProduct, mul_comm]
      ring
    _ ≤ _ := by rw [← dist_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_logm_sub_le ..) _

theorem exists_flat_at (t : ℝ) :
    ∃ g v, p = flat g ((-t) • v) ∧ q = flat g ((1-t) • v) := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  refine ⟨(diagE ((1/2 : ℝ) • (t • b))).gl * g, b, ?_, ?_⟩
  · rw [flat_shift, neg_smul, add_neg_cancel]
  · rw [flat_shift, ← add_smul, add_sub_cancel, one_smul]

theorem dsq_cat (r : SPD n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (p.chord q t).dsq r ≤ (1-t)*p.dsq r + t*q.dsq r - t*(1-t)*p.dsq q := by
  obtain ⟨g,v,rfl,rfl⟩ := exists_flat_at p q t
  obtain ⟨x,rfl⟩ : ∃ x : SPD n, r = x.pull g := ⟨_, (inv_pull_cancel r g).symm⟩
  have d : (flat g ((-t) • v)).dsq (flat g ((1-t) • v)) = v ⬝ᵥ v := by
    rw [dsq_flat, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [d, chord_flat, smul_smul, smul_smul, ← add_smul,
    show (1-t)* -t + t*(1-t) = 0 by ring, zero_smul, flat_zero]
  simp only [flat, dsq_pull]
  have a := mul_le_mul_of_nonneg_left (x.diagonal_support ((-t) • v)) (sub_nonneg.mpr ht.2)
  have b := mul_le_mul_of_nonneg_left (x.diagonal_support ((1-t) • v)) ht.1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
  linear_combination a+b

end OAI.NumberTheory.RankCircuits.SPD
