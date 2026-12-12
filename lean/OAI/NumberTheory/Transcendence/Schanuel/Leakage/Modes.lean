module
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth

/-!
# Leakage mode count
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Circuit Presentation Filter Matrix
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

/-- Signal-scale nominal mode range. -/
def Tuned (w : ThermalScale ι) (D : ι → ℕ) (η H : ℝ) : Prop :=
  0 < η ∧ 0 < H ∧ ∀ᶠ i in w.U,
    η ≤ w.temp i * (D i : ℝ) * H ∧ w.temp i * (D i : ℝ) * H ≤ 4*η

namespace Tuned
variable {D : ι → ℕ} {η H : ℝ}

theorem tendsto (h : Tuned w D η H) :
    Tendsto (fun i => (D i : ℝ)) w.U atTop := by
  rw [tendsto_atTop]
  intro b
  have e : Tendsto (fun i => w.temp i * b * H) w.U (𝓝 0) := by
    simpa using ((tendsto_temp_zero w).mul_const b).mul_const H
  filter_upwards [h.2.2, e.eventually (ge_mem_nhds h.1)] with i hi hb
  exact (le_of_mul_le_mul_left · (w.temp_pos i))
    (le_of_mul_le_mul_right (hb.trans hi.1) h.2.1)

/-- Mode overhead is subexponential. -/
theorem bound (h : Tuned w D η H) :
    Bound w (fun i => (D i : ℝ)) 0 := by
  intro δ hδ
  have hp := h.2.1
  have e : Tendsto (fun i => 4*η*w.temp i) w.U (𝓝 0) := by
    simpa using (tendsto_temp_zero w).const_mul (4*η)
  filter_upwards [h.2.2, e.eventually (ge_mem_nhds
    (show 0 < H * δ^2 / 2 by positivity))] with i hi h'
  have t := w.temp_pos i
  rw [Real.norm_natCast]
  calc
    _ ≤ 4*η / (H*w.temp i) := by
      rw [le_div_iff₀ (by positivity)]
      simpa only [mul_comm, mul_assoc, mul_left_comm] using hi.2
    _ ≤ (δ/w.temp i)^2/2 := by field_simp; linarith only [h']
    _ ≤ _ := by simpa using Real.pow_div_factorial_le_exp (δ/w.temp i) (by positivity) 2

theorem bound_sqrt (h : Tuned w D η H) :
    Bound w (fun i => Real.sqrt (D i)) 0 := by
  refine h.bound.of_norm_le ?_
  filter_upwards [h.tendsto.eventually (eventually_ge_atTop 1)] with i hi
  rw [Real.norm_eq_abs, Real.norm_natCast, abs_of_nonneg (by positivity)]
  exact Real.sqrt_le_left (by positivity) |>.mpr (by nlinarith)

theorem tendsto_log (h : Tuned w D η H) :
    Tendsto (fun i => w.temp i * Real.log (D i)) w.U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨b,hb,hb'⟩ := exists_between hδ
  filter_upwards [h.bound b hb,
    h.tendsto.eventually (eventually_ge_atTop 1)] with i hi hd
  rw [Real.norm_natCast] at hi
  rw [dist_zero_right, Real.norm_of_nonneg
    (mul_nonneg (w.temp_pos i).le (Real.log_nonneg hd)), mul_comm]
  exact lt_of_le_of_lt ((le_div_iff₀ (w.temp_pos i)).mp (by
    rw [Real.log_le_iff_le_exp (by linarith)]
    exact hi)) hb'

/-- Choose how many rows to protect in a shrink step.
The cost of amplifying these rows is suppressed by the square root
of their fraction; higher rows are covered by Schwarz amplification
at radius `exp (-H)`. -/
theorem exists_low [∀ i, NeZero (D i)] (h : Tuned w D η H)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ < η) :
    ∃ j : ∀ i, Fin (D i),
      Tendsto (fun i => ((j i).val : ℝ) / D i) w.U (𝓝 (δ / η)) ∧
      ∀ᶠ i in w.U, δ / w.temp i ≤ ((j i).val : ℝ) * H := by
  have hη := h.1
  have Dpos (i) : (0:ℝ) < D i := Nat.cast_pos.mpr (NeZero.pos _)
  let f i := ⌈(D i : ℝ) * (δ/η)⌉₊
  have hlo (i) : (D i : ℝ) * (δ/η) ≤ f i := Nat.le_ceil _
  have hhi (i) : (f i : ℝ) ≤ D i * (δ/η) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlim : Tendsto (fun i => (f i : ℝ) / D i) w.U (𝓝 (δ/η)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun i => δ/η + (D i : ℝ)⁻¹) tendsto_const_nhds ?_ ?_ ?_
    · simpa using h.tendsto.inv_tendsto_atTop |>.const_add (δ/η)
    · intro i
      rw [le_div_iff₀ (Dpos i), mul_comm]
      exact hlo i
    · intro i
      rw [div_le_iff₀ (Dpos i), add_mul, inv_mul_cancel₀ (Dpos i).ne', mul_comm]
      exact hhi i
  let j (i : ι) : Fin (D i) := if h : f i < D i then ⟨f i,h⟩ else 0
  have hj : ∀ᶠ i in w.U, (j i).val = f i := by
    filter_upwards [hlim.eventually (gt_mem_nhds ((div_lt_one hη).mpr hd))] with i hi
    have : f i < D i := by exact_mod_cast (div_lt_one (Dpos i)).mp hi
    simp [j,this]
  refine ⟨j,hlim.congr' (hj.mono fun i e => by simp only [e]), ?_⟩
  have hp := h.2.1
  filter_upwards [h.2.2,hj] with i hi e
  rw [e, div_le_iff₀ (w.temp_pos i)]
  calc
    δ = δ/η * η := by field_simp
    _ ≤ δ/η * (w.temp i * D i * H) := by gcongr; exact hi.1
    _ = D i * (δ/η) * H * w.temp i := by ring
    _ ≤ _ := by have := w.temp_pos i; gcongr; exact hlo i

end Tuned

theorem exists_tuned_dyadic (w : ThermalScale ι) {η H : ℝ}
    (hη : 0 < η) (hH : 0 < H) :
    ∃ n : ι → ℕ, Tuned w (fun i => 2 ^ n i) η H := by
  let f i := η / (w.temp i * H)
  choose n hn hn' using fun i =>
    exists_nat_pow_near (le_max_left 1 (f i)) (show (1:ℝ) < 2 by norm_num)
  have ev : ∀ᶠ i in w.U, w.temp i * H ≤ η := by
    exact ((tendsto_temp_zero w).mul_const H).eventually (ge_mem_nhds (show 0*H < η by simpa))
  refine ⟨fun i => n i + 1,hη,hH,?_⟩
  filter_upwards [ev] with i hi
  push_cast
  have t := w.temp_pos i
  have pos : 0 < w.temp i * H := by positivity
  have e : max 1 (f i) = f i := max_eq_right (by unfold f; rw [le_div_iff₀ pos, one_mul]; exact hi)
  have lo := (le_div_iff₀ pos).mp ((hn i).trans e.le)
  have hi := (div_le_iff₀ pos).mp (e.ge.trans (hn' i).le)
  constructor
  · exact hi.trans (le_of_eq (by ring))
  rw [pow_succ]
  linarith only [lo,hη]
