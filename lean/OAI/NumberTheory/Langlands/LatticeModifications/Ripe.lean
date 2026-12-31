module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedFocus
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Msg.Peels
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration

/-!
# Wide messages and short tests

Paper 4 `shell:row`, `shell:cal`, `shell:active`. The conditions used on
messages at one microscope size. Even after changing widths, these let us
use the same small error scale, called `soot`. No rapid decay assumption
on the size of the prime/digit in the full experiment is needed.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Micro

/-- Standard basis threshold for short tests. -/
def coarse (m : Micro) : ℝ := m.bandwidth / m.lg ^ 3

lemma coarse_pos (m : Micro) : 0 < m.coarse := by unfold coarse; positivity

positivity_by Micro.coarse _ using coarse_pos

/-- Super-polynomially small error at the level of one message. -/
def soot (m : Micro) : ℝ := exp (-(m.lg ^ 2))

lemma soot_pos (m : Micro) : 0 < m.soot := exp_pos _

positivity_by Micro.soot _ using soot_pos

end Micro

namespace Compression

open EN
variable {ι : Type} [Fintype ι] {M : Lab finiteKit}

/-- Uncorrected length per unit rate, duration one, height zero. -/
def Msg.weight (z : Msg ι Unit M) : ℝ := ∑ i, -log (z.σ i)

/-- Calibrated squared norm per unit rate, duration one, height zero. -/
def Msg.disp (z : Msg ι Unit M) (H : Geo finiteKit) (w : ℝ) : ℝ :=
  z.weight + correction H w z

/-- A message which will activate given a short test with basis threshold K. -/
structure RipeAt (m : Micro) (K : ℝ) (z : Msg ι Unit M) : Prop where
  valid : z.Valid
  dim_pos : 0 < Nat.card ι
  dim_le : (Nat.card ι : ℝ) ≤ m.lg
  logs (i : ι) : -log (z.σ i) ∈ Set.Icc (m.lg ^ 5) (m.lg ^ 10)
  smooth {s} (hs : z.smooth = some s) :
    (s.scale.d.val : ℝ) ≤ m.lg ∧ -log s.scale.η ≤ m.lg ^ 12
  k_ok : K ∈ Set.Icc 1 (exp (m.lg ^ 10))
  separation (i : ι) : K * z.σ i ≤ exp (-(m.lg ^ 4))
  peels : z.Peels (100 * K) (exp (-(m.lg ^ 4))) (m.lg ^ 220)
  size : log (Nat.card M) ≤ m.lg ^ 220

/-- Standard condition. -/
abbrev Ripe (m : Micro) (z : Msg ι Unit M) := RipeAt m m.coarse z

variable {m : Micro} {K K' : ℝ} {z : Msg ι Unit M}

lemma RipeAt.mono (hz : RipeAt m K z) (h0 : 1 ≤ K') (h : K' ≤ K) :
    RipeAt m K' z where
  valid := hz.valid
  dim_pos := hz.dim_pos
  dim_le := hz.dim_le
  logs := hz.logs
  smooth := hz.smooth
  k_ok := ⟨h0,h.trans hz.k_ok.2⟩
  separation i := (mul_le_mul_of_nonneg_right h (hz.valid.pos i).le).trans (hz.separation i)
  peels := Msg.Peels.mono hz.peels (by gcongr) le_rfl le_rfl
  size := hz.size

lemma RipeAt.weight (h : RipeAt m K z) :
    z.weight ∈ Set.Icc (m.lg ^ 5) (m.lg ^ 11) := by
  have hw : (Nat.card ι : ℝ) * m.lg ^ 5 ≤ z.weight := by
    simpa only [Msg.weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h.logs i).1)
  have hw' : z.weight ≤ (Nat.card ι : ℝ) * m.lg ^ 10 := by
    simpa only [Msg.weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h.logs i).2)
  refine ⟨le_trans ?_ hw, hw'.trans ?_⟩
  · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h.dim_pos)
  · rw [pow_succ' _ 10]
    exact mul_le_mul_of_nonneg_right h.dim_le (by positivity)

end Compression
end OAI.NumberTheory.Langlands.LatticeModifications
