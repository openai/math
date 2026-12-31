module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Branch

/-!
Clip the tilt profile into the fee range; tail reward/Young bound.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {J : Type} [Fintype J]

namespace Bench

variable {b : Bench L} (h : b.Ready)
variable {F : FlagChain L n} {B T D δ p : ℝ} {V C : L}
variable (m : Bin F b.reg (b.raised B C) δ)

def cap (B s : ℝ) := min B (max 0 s)
def spill (B s : ℝ) := s - cap B s

lemma cap_mono (B : ℝ) : Monotone (cap B) := by
  intro x y e
  unfold cap
  gcongr

lemma spill_mono (B : ℝ) : Monotone (spill B) := by
  intro x y e
  unfold spill cap
  grind

private lemma cap_le {M y s z : ℝ} (hz : z = spill B s) (hB : 0 ≤ B)
    (hl : M*y ≤ M*s) (hu : M*s ≤ M*y + B*M) :
    z^2 * M ≤ z * (M*y) := by
  unfold spill cap at hz
  rcases le_total s 0 with e | e
  · rw [max_eq_left e, min_eq_right hB, sub_zero] at hz
    rw [hz]
    linarith only [mul_le_mul_of_nonpos_left hl e]
  rw [max_eq_right e] at hz
  rcases le_total s B with u | u
  · rw [min_eq_right u, sub_self] at hz
    simp [hz]
  rw [min_eq_left u] at hz
  rw [hz]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr u)]

local notation "s" => rate F (b.raised B C)
local notation "tail" => spill B ∘ s

include h m in
lemma norm_tail (hB : 0 ≤ B) : F.normSq tail ≤ b.w.toReal := by
  have hv : F.normSq tail ≤ F.readout b.v tail := by
    apply Finset.sum_le_sum
    intro i _
    change _ ≤ tail i * inc F b.v i
    rw [← rate_inc]
    apply cap_le rfl hB
    · rw [rate_inc, rate_inc, inc_raised]
      exact le_add_of_nonneg_right (mul_nonneg hB (rk_nonneg _))
    · rw [rate_inc, rate_inc, inc_raised]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (rk_mono le_top) hB)
  suffices F.normSq tail ≤ F.reward b.v tail from this.trans
    (reward_real F h.finite m.leg ((spill_mono B).comp_antitone m.anti))
  unfold FlagChain.reward
  linarith only [hv]

/- Conjugate bound used after separating the clipped profile. -/
private lemma young (hD : 1 ≤ D) (hB : 0 ≤ B)
    {x y z r M v c d e P : ℝ}
    (hz : z = spill B r) (hM : 0 ≤ M)
    (hy : M*r = M*y + B*c)
    (hd : |v-c| ≤ d) (hm : d ≤ M)
    (he : |e| ≤ P*M) :
    B * (x*v) - toll D M x y ≤
      cap B r * (M*x + e) - r*e +
      D * (z^2 * M) + P^2 * M + D * B^2 * d := by
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have q (u t : ℝ) : 2*u*t ≤ u^2/D + D*t^2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hD']
    linarith only [sq_nonneg (u - D*t)]
  have hv : 2*B*x*(v-c) ≤ M*(x^2/D) + 2*D*B^2*d := by
    have q1 := mul_le_mul_of_nonneg_right (q |x| B) hd0
    rw [sq_abs] at q1
    have q2 : x*(v-c) ≤ |x| * d := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      gcongr
    linarith only [q1, mul_le_mul_of_nonneg_left q2 hB,
      mul_le_mul_of_nonneg_right hm (div_nonneg (sq_nonneg x) hD'.le),
      show 0 ≤ D*B^2*d by positivity]
  have ht : 2*z*e ≤ D*z^2*M + 2*P^2*M := by
    have q2 : z*e ≤ |z| * (P*M) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      gcongr
    have q3 : 2*|z| * P ≤ z^2 + P^2 := by
      linarith only [sq_nonneg (|z| - P), sq_abs z]
    linarith only [q2, mul_le_mul_of_nonneg_right q3 hM,
      mul_le_mul_of_nonneg_right hD (mul_nonneg (sq_nonneg z) hM),
      mul_nonneg (sq_nonneg P) hM]
  unfold toll
  unfold spill at hz
  linarith only [hv, ht, mul_le_mul_of_nonneg_right (q x z) hM,
    congrArg (x * ·) hy, congrArg (· * (M*x + e)) hz]

include h m in
lemma tax (hD : 1 ≤ D) (hB : 0 ≤ B)
    {e : L → ℝ} {P} (he : ∀ U W, |e U - e W| ≤ P * rdist U W) (V : L) :
    B * F.bonus (rate F b.h) V - ∑ i, b.loss F D i ≤
      F.readout (fun x => b.h x + e x) (cap B ∘ s) - F.readout e s +
      D * b.w.toReal + P^2 * rk (⊤ : L) + D * B^2 * rdist V C := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  rw [← F.sum_mass, F.bonus_eq_sum]
  apply le_trans _ (add_le_add (add_le_add
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (norm_tail h m hB) hD0)) (le_refl _))
    (mul_le_mul_of_nonneg_left (project_dist F V C) (by positivity)))
  unfold FlagChain.readout FlagChain.normSq
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_sub_add_comm]
  have hi : b.h (F.hi i) - b.h (F.lo i) = _ := (rate_inc F b.h i).symm
  rw [hi]
  refine young hD hB rfl (F.mass_nonneg _) ?_
    (abs_rk_sub_le_rdist (project F i V) (project F i C)) ?_ ?_
  · rw [rate_inc, rate_inc, inc_raised]
  · rw [rdist_eq]
    exact (sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top)
  · apply (he _ _).trans
    rw [rdist_comm, rdist_of_le (F.le _)]
    exact le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench
