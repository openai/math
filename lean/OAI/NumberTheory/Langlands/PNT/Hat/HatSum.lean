module

public import OAI.NumberTheory.Langlands.PNT.Hat
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Summing the Laplace transform over a multiset controlled by Poisson kernels.
Geometrically spaced scales.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.Hat
open Real Finset

/-- Variant of the Poisson kernel. -/
def kernel (r : ℝ) (z : ℂ) : ℝ := r / (max r |z.im|)^2

lemma kernel_nonneg {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : 0 ≤ kernel r z := by
  unfold kernel; positivity

/-- Parameters for recovering ordinary prime sums from the explicit formula.
A right endpoint transition of width `exp(-u)`; zero bound `σ` up to
height `exp(2u)`. -/
structure Scales where
  S : ℝ
  hs : 1/2 ≤ S
  u : ℝ
  hu : 1 ≤ u
  us : u ≤ 1 + S
  σ : ℝ
  hσ : 1/2 ≤ σ
  σ1 : σ ≤ 1
  tail : (1-σ) * (1+S) ≤ u

namespace Scales
variable (p : Scales)

def hat : Hat :=
  ⟨p.S, p.S + exp (-p.u), p.hs, lt_add_of_pos_right _ (exp_pos _)⟩

lemma width : p.hat.t - p.hat.s = exp (-p.u) := add_sub_cancel_left ..

lemma width_le : p.hat.t - p.hat.s ≤ 1 := by
  rw [p.width, exp_le_one_iff]; linarith [p.hu]

lemma t_le : p.hat.t ≤ 1 + p.S := by
  rw [add_comm, ← sub_le_iff_le_add']
  exact p.width_le

lemma σ_nonneg : 0 ≤ p.σ := by linarith [p.hσ]
lemma S_nonneg : 0 ≤ p.S := by linarith [p.hs]

def E : ℝ := exp (p.σ * (1+p.S))

lemma one_le_E : 1 ≤ p.E := by
  have := p.σ_nonneg; have := p.S_nonneg
  unfold E; rw [one_le_exp_iff]; exact mul_nonneg p.σ_nonneg (by positivity)

lemma E_pos : 0 < p.E := exp_pos _

lemma exp_le_E : exp (p.σ * p.hat.t) ≤ p.E :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left p.t_le p.σ_nonneg)

lemma tail_le : exp p.hat.t * exp (-p.u) ≤ p.E := by
  rw [E, ← exp_add, exp_le_exp]
  linarith [p.t_le, p.tail]

lemma one_le_range : 1 ≤ exp (2*p.u) := by
  rw [one_le_exp_iff]; linarith [p.hu]

def Good (z : ℂ) : Prop :=
  z.re ≤ 1 ∧ (|z.im| ≤ exp (2*p.u) → z.re ≤ p.σ)

private def bulk (z : ℂ) : ℝ :=
  ∑ j ∈ range (⌊2*p.u⌋₊ + 1), kernel (exp j) z

variable {z : ℂ}

private lemma small (hz : p.Good z) (hz' : |z.im| ≤ 1) :
    ‖p.hat.L z‖ ≤ p.E * (1+p.S) * kernel 1 z := by
  refine (p.hat.L_le p.σ_nonneg (hz.2 (hz'.trans p.one_le_range))).trans ?_
  rw [kernel, max_eq_left hz', one_pow, div_one, mul_one]
  exact mul_le_mul p.exp_le_E p.t_le p.hat.t_pos.le p.E_pos.le

private lemma medium (hz : p.Good z) (hz₁ : 1 < |z.im|) (hz₂ : |z.im| ≤ exp (2*p.u)) :
    ‖p.hat.L z‖ ≤ 6 * p.E * p.bulk z := by
  let j := ⌊log |z.im|⌋₊
  have hpos : 0 < |z.im| := by linarith
  have hj : j ∈ range (⌊2*p.u⌋₊ + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ((log_le_iff_le_exp hpos).mpr hz₂)))
  have lo : exp j ≤ |z.im| :=
    (le_log_iff_exp_le hpos).mp (Nat.floor_le (log_nonneg hz₁.le))
  have hi : |z.im| ≤ 3 * exp j := by
    calc
      _ ≤ exp ((j : ℝ) + 1) := (log_le_iff_le_exp hpos).mp (Nat.lt_floor_add_one _).le
      _ ≤ 3 * exp j := by rw [exp_add, mul_comm]; gcongr; exact exp_one_lt_three.le
  have := p.E_pos
  calc
    _ ≤ 6 * p.E * kernel (exp j) z := by
      rw [kernel, max_eq_right lo, ← mul_div_assoc, le_div_iff₀ (by positivity), sq,
        ← mul_assoc, mul_comm ‖p.hat.L z‖ |z.im|]
      calc
        _ ≤ (‖z‖ * ‖p.hat.L z‖) * |z.im| := by
          gcongr; exact Complex.abs_im_le_norm z
        _ ≤ (2 * p.E) * (3 * exp j) := by
          gcongr 1
          exact (p.hat.L_le' p.σ_nonneg (hz.2 hz₂)).trans
            (mul_le_mul_of_nonneg_left p.exp_le_E (by norm_num))
        _ = _ := by ring
    _ ≤ _ := by
      gcongr
      exact single_le_sum (fun _ _ => kernel_nonneg (exp_pos _).le z) hj

private lemma large (hz : p.Good z) (hz' : exp (2*p.u) ≤ |z.im|) :
    ‖p.hat.L z‖ ≤ 10 * p.E * kernel (exp (2*p.u)) z := by
  have hpos := (exp_pos _).trans_le hz'
  rw [kernel, max_eq_right hz', ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ ‖z‖^2 * ‖p.hat.L z‖ := by gcongr; exact Complex.abs_im_le_norm z
    _ ≤ 10 * exp (1 * p.hat.t) * (p.hat.t-p.hat.s)⁻¹ :=
        p.hat.L_le'' zero_le_one hz.1 p.width_le
    _ = 10 * (exp p.hat.t * exp (-p.u)) * exp (2*p.u) := by
      rw [p.width, ← exp_neg, neg_neg, one_mul, ← mul_assoc, mul_assoc (10 * _),
        ← exp_add (-p.u), show -p.u + 2*p.u = p.u by ring]
    _ ≤ _ := by gcongr; exact p.tail_le

private lemma pointwise (hz : p.Good z) :
    ‖p.hat.L z‖ ≤ p.E * (1+p.S) * kernel 1 z + 6 * p.E * p.bulk z +
      10 * p.E * kernel (exp (2*p.u)) z := by
  have a := p.E_pos
  have b := p.S_nonneg
  have c := kernel_nonneg zero_le_one z
  have d : 0 ≤ p.bulk z := sum_nonneg (fun _ _ => kernel_nonneg (exp_pos _).le z)
  have e := kernel_nonneg (exp_pos (2*p.u)).le z
  rcases le_or_gt |z.im| (exp (2*p.u)) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rcases le_or_gt |z.im| 1 with g | g
    · exact le_add_of_le_of_nonneg (p.small hz g) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (p.medium hz g h)
  · exact le_add_of_nonneg_of_le (by positivity) (p.large hz h.le)

variable {ι : Type*} {w : ι → ℝ} {ρ : ι → ℂ} {s : Finset ι} {K : ℝ}

private lemma sum_bulk
    (hK : 0 ≤ K)
    (hc : ∀ r : ℝ, 1 ≤ r → r ≤ exp (2*p.u) →
      ∑ i ∈ s, w i * kernel r (ρ i) ≤ K) :
    ∑ i ∈ s, w i * p.bulk (ρ i) ≤ 3 * (1+p.S) * K := by
  simp only [bulk, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range (⌊2*p.u⌋₊ + 1), K := by
      apply sum_le_sum; intro j hj
      apply hc
      · exact one_le_exp_iff.mpr (by positivity)
      · rw [exp_le_exp]
        exact (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_lt_succ (mem_range.mp hj))).trans
          (Nat.floor_le (by linarith [p.hu]))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      gcongr
      linarith [p.hu, p.us, Nat.floor_le (show 0 ≤ 2*p.u by linarith [p.hu])]

lemma sum_le (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < w i → p.Good (ρ i))
    (hc : ∀ r : ℝ, 1 ≤ r → r ≤ exp (2*p.u) →
      ∑ i ∈ s, w i * kernel r (ρ i) ≤ K) :
    ∑ i ∈ s, w i * ‖p.hat.L (ρ i)‖ ≤ 29 * p.E * (1+p.S) * K := by
  have h1 := hc 1 le_rfl p.one_le_range
  have hK : 0 ≤ K := le_trans (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (kernel_nonneg zero_le_one _)) h1
  have a := p.E_pos
  have b := p.S_nonneg
  calc
    _ ≤ p.E * (1+p.S) * ∑ i ∈ s, w i * kernel 1 (ρ i) +
        6 * p.E * ∑ i ∈ s, w i * p.bulk (ρ i) +
        10 * p.E * ∑ i ∈ s, w i * kernel (exp (2*p.u)) (ρ i) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro i _
      rcases (hw i).eq_or_lt with h | h
      · simp [← h]
      exact (mul_le_mul_of_nonneg_left (p.pointwise (hz i h)) h.le).trans
        (le_of_eq (by ring))
    _ ≤ p.E * (1+p.S) * K + 6 * p.E * (3 * (1+p.S) * K) + 10 * p.E * K := by
      have hb := p.sum_bulk hK hc
      have hl := hc _ p.one_le_range le_rfl
      gcongr
    _ ≤ _ := by linarith [show 0 ≤ p.E * p.S * K by positivity]

end Scales

lemma line_le (H : Hat) {z : ℂ} (hz : z.re = 1/2) :
    (H.t-H.s) * ‖H.L z‖ ≤ 200 * exp (H.t/2) * kernel 1 z := by
  have d := sub_pos.mpr H.lt
  have d_le : H.t-H.s ≤ 2 * exp (H.t/2) := by linarith [add_one_le_exp (H.t/2), H.hs]
  have w : max 1 |z.im| ≤ 2 * ‖z‖ :=
    max_le (by linarith [Complex.re_le_norm z])
      (by linarith [Complex.abs_im_le_norm z, norm_nonneg z])
  have r := H.L_sq (by norm_num : (0:ℝ) ≤ 1/2) hz.le
  rw [one_div_mul_eq_div] at r
  rw [kernel, ← mul_div_assoc, mul_one,
    le_div_iff₀ (pow_pos (zero_lt_one.trans_le (le_max_left ..)) _)]
  calc
    _ ≤ (H.t-H.s) * ‖H.L z‖ * (2 * ‖z‖)^2 := by gcongr
    _ = 4 * (H.t-H.s) * (‖z‖^2 * ‖H.L z‖) := by ring
    _ ≤ 4 * (H.t-H.s) * (2 * exp (H.t/2) * (H.t-H.s)⁻¹ + 8 * 3) := by
      gcongr 1
      refine r.trans ?_
      gcongr
      exact (exp_le_exp.mpr (by norm_num)).trans exp_one_lt_three.le
    _ = 8 * exp (H.t/2) + 96 * (H.t-H.s) := by field_simp; ring
    _ ≤ _ := by linarith

end OAI.NumberTheory.Langlands.PNT.Hat
