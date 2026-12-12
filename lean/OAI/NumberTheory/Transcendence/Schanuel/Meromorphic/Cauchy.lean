module

public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Accuracy
public import OAI.Analysis.TensorNorm

/-! # Exponential Cauchy estimates, also for matrices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Real Metric Topology Filter PowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {c : ℂ} {r b : ℝ} {f : ℂ → E}

def Disk (c : ℂ) (r b : ℝ) (f : ℂ → E) : Prop :=
  ∀ z, dist z c ≤ exp (-r) → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ exp b

lemma Disk.onDisk (h : Disk c r b f) : Curves.Continuation.OnDisk r b c f where
  diff := (show AnalyticOnNhd ℂ f (closedBall c (exp (-r))) from fun z hz => (h z hz).1)
    |>.differentiableOn |>.diffContOnCl_ball Set.Subset.rfl
  bound z hz := (h z hz.le).2

lemma Disk.analytic (h : Disk c r b f) : AnalyticAt ℂ f c :=
  (h c (by simpa using exp_nonneg _)).1

variable [CompleteSpace E]

lemma Disk.cauchy (h : Disk c r b f) (n : ℕ) :
    ‖tcoeff f c n‖ ≤ exp (b + n*r) :=
  h.onDisk.tcoeff n

lemma sum_tcoeff {s : ℝ} (hf : DifferentiableOn ℂ f (ball c s))
    {z} (hz : z ∈ ball c s) :
    HasSum (fun n => (z-c)^n • tcoeff f c n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n => by
    rw [tcoeff, smul_comm]

lemma Disk.tail (h : Disk c r b f) {s : ℝ} (hs : r+1 ≤ s)
    {z} (hz : dist z c ≤ exp (-s)) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, (z-c)^k • tcoeff f c k - f z‖ ≤
      exp (b + 1 + (r-s)*n) := by
  have inb : z ∈ ball c (exp (-r)) := hz.trans_lt (exp_lt_exp.mpr (by linarith))
  have small : exp (r-s) < 1 := exp_lt_one_iff.mpr (by linarith)
  have est k : ‖(z-c)^k • tcoeff f c k‖ ≤ exp b * exp (r-s) ^ k := by
    rw [norm_smul, norm_pow, ← dist_eq_norm]
    calc
      _ ≤ exp (-s)^k * exp (b + k*r) := by gcongr; exact h.cauchy k
      _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]; ring_nf
  refine (norm_sub_le_of_geometric_bound_of_hasSum small est
    (sum_tcoeff h.onDisk.diff.differentiableOn inb) n).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - exp (r-s)), ← exp_nat_mul, ← exp_add]
  have e : exp 1 * exp (r-s) ≤ 1 := by rw [← exp_add]; exact exp_le_one_iff.mpr (by linarith)
  rw [show b+1+(r-s)*n = b+n*(r-s)+1 by ring, exp_add _ 1, mul_assoc]
  exact le_mul_of_one_le_right (exp_nonneg _) (by linarith [add_one_le_exp 1])

lemma Disk.high (h : Disk c r b f) {s : ℝ} (hs : r+1 ≤ s)
    {z} (hz : dist z c ≤ exp (-s)) (n : ℕ) (hv : ∀ k < n, tcoeff f c k = 0) :
    ‖f z‖ ≤ exp (b + 1 + (r-s)*n) := by
  have t := h.tail hs hz n
  rw [Finset.sum_eq_zero (fun k hk => by rw [hv k (Finset.mem_range.mp hk), smul_zero]),
    zero_sub, norm_neg] at t
  exact t

lemma map_tcoeff (hf : AnalyticAt ℂ f c) (g : E →L[ℂ] ℂ) (n : ℕ) :
    g (tcoeff f c n) = coeff n (taylorSeries c (fun z => g (f z))) := by
  symm
  refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => g (tcoeff f c n)) ?_ n
  obtain ⟨s,hs,h⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds c hs] with z hz
  refine (g.hasSum (sum_tcoeff h.differentiableOn hz)).congr_fun fun k => ?_
  simp [mul_comm]

lemma tcoeff_scalar (g : ℂ → ℂ) (n : ℕ) :
    tcoeff g c n = coeff n (taylorSeries c g) := by
  simp [tcoeff, coeff_taylorSeries, div_eq_inv_mul]

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

lemma tcoeff_apply {f : ℂ → Matrix m n ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ) (a b) :
    tcoeff f c k a b = coeff k (taylorSeries c (fun z => f z a b)) :=
  map_tcoeff hf ((Matrix.entryLinearMap ℂ ℂ a b).mkContinuous 1
    (fun x => by rw [one_mul]; exact Matrix.norm_entry_le_l2_opNorm x a b)) k

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
