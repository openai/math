module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Basic
public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Sort
public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Box

/-!
## Exact probe tracks and endpoint regrets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

section
variable (l : Option ι)

lemma strike_low {z} (hz : z < -(2*M p)) : r.strike n l z = ⊤ := by
  rw [strike, (D.probe_bound l).cut_top (by linarith [M_pos p])]
  exact r.gate_top n

lemma strike_high {z} (hz : 2*M p < z) : r.strike n l z = ⊥ := by
  rw [strike, (D.probe_bound l).cut_bot (by linarith [M_pos p])]
  exact r.gate_bot n

end

variable (i : ι)

/-- Probe reading for i. -/
def signal : Track r.Tan where
  atZ := r.strike n (some i)
  anti _ _ h := r.gate_mono n (antitone_cut _ h)
  finite := ((D.step (some i)).image (r.gate n)).subset
    (by rintro _ ⟨z,rfl⟩; exact ⟨_,⟨z,rfl⟩,rfl⟩)
  low := (eventually_lt_atBot _).mono fun _ => r.strike_low n _
  high := (eventually_gt_atTop _).mono fun _ => r.strike_high n _

lemma signal_box : Boxed p (r.signal n i) where
  lo := r.strike_low n _
  hi := r.strike_high n _

/-- Endpoint regret (including charge at the single-endpoint rate). -/
def miss (z : ℝ) (x : r.Tan) :=
  (N ι / ρ p) * r.h x - r.P n (some i) 1 x + z * r.ν (some i) x + r.premium (some i) z

lemma miss_signal (z) : r.miss n i z (r.signal n i z) = 0 := by
  change r.miss n i z (r.strike ..) = 0
  rw [miss, h_strike]
  linear_combination -r.exercise n (some i) one_pos z

variable [Nonempty ι]

lemma miss_sorts : Sorts (r.ν (some i)) (r.miss n i) where
  nn z x := by
    have t := (r.signed_le n (some i) one_pos z x).trans (r.tail_le n _ one_pos z x)
    have h := mul_nonneg (div_pos (N_pos ι) (ρ_pos p)).le (r.h_nn x)
    unfold miss
    linarith
  cont x := (continuous_const.add (continuous_id.mul continuous_const)).add
    (r.premium_continuous _)
  sub z x y := by
    unfold miss
    linear_combination r.one_sub n i x y + z * (r.ν (some i)).add x y
  slope := by intros; unfold miss; ring
  low := (r.signal n i).low.mono fun z h => h ▸ r.miss_signal n i z
  high := (r.signal n i).high.mono fun z h => h ▸ r.miss_signal n i z

/-- Average miss. -/
def penalty (z : ℝ) (x : r.Tan) := 𝔼 j, r.miss n j z x

lemma error_signal (X) {t} (ht : 0 < t) :
    error (r.ν (some i)) X (r.signal n i) ≤
      2*t * (r.ν (some i)) ⊤ + (2/t) * (∫ z, r.miss n i z (X z)) := by
  simpa [miss_signal] using (r.miss_sorts n i).bound X (r.signal n i) ht

omit [Nonempty ι] in
lemma penalty_out {X} (bx : Boxed p X) {z} (hz : z ∉ strip p) :
    r.penalty n z (X z) = 0 := by
  have h (j) : r.miss n j z (X z) = 0 := by
    rw [bx.agree (r.signal_box n j) hz, miss_signal]
  simp [penalty, h]

lemma penalty_eq (z x) :
    r.penalty n z x = (N ι / ρ p) * r.h x - r.voices n 1 x +
      z * r.ν none x + (𝔼 i, r.premium (some i) z) := by
  simp [penalty, miss, voices, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, ν_avg]

lemma int_penalty (X : Track r.Tan) : Integrable fun z => r.penalty n z (X z) := by
  simp only [penalty, Finset.expect, NNRat.smul_def]
  exact (integrable_finsetSum _ fun i _ => (r.miss_sorts n i).integrable X).const_mul _

lemma error_mean (X) {t} (ht : 0 < t) :
    (𝔼 i, error (r.ν (some i)) X (r.signal n i)) ≤
      2*t + (2/t) * (∫ z, r.penalty n z (X z)) := by
  apply (avg_le fun i => r.error_signal n i X ht).trans_eq
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, ν_avg, ν_total, mul_one]
  simp only [penalty, Finset.expect, NNRat.smul_def]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (r.miss_sorts n i).integrable X)]

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
