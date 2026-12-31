module

public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
public import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.Probability.Langlands.Call

/-!
# Pairing against a cut, call prices and prefix cap

Basic bound by integrating the gaps between two flags. Then an upper bound
for the pairing of a product flag with a cut that satisfies a prefix rank bound
on the second factor. No L² assumptions.
-/

public section
noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Score

open Probability.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {F G : Score L}


private theorem pair_ind_shift (hf : F.L1) (x : L) (s : ℝ) :
    let z (t : ℝ) := rk (x ⊓ F.ge (t + s)) - if t ≤ 0 then rk x else 0
    Integrable z ∧ F.pair (.ind x) - s * rk x = ∫ t, z t := by
  have e : (F.addConst (-s)).pair (.ind x) = F.pair (.ind x) - s * rk x := by
    have rf := F.realizes_fst (.ind x)
    have rx := F.realizes_snd (.ind x)
    conv_rhs => rw [rf.pair rx, ← mean_ind, rx.mean]
    rw [(rf.addConst _).pair rx]
    simp only [sub_mul, ← sub_eq_add_neg]
    rw [integral_sub (rf.integrable_mul_right rx hf (bounded_ind x))
      ((rx.integrable (bounded_ind x).l2.l1).const_mul _), integral_const_mul]
  rw [← e]
  simpa only [ge_addConst, sub_neg_eq_add] using pair_ind_by_layer (hf.addConst (-s)) x

/-- A call price controls how much the pairing can change. -/
theorem pair_fall_sub_le_call (hf : F.L1) (hg : G.L1) (x : L) (s : ℝ) :
    F.pair (.ind x) - s * rk x - G.pair (.ind x) ≤ callPayoff (F.diffLaw G) s := by
  obtain ⟨hi, e⟩ := pair_ind_shift hf x s
  obtain ⟨hj, d⟩ := pair_ind_by_layer hg x
  rw [e, d, ← integral_sub hi hj, ← integral_gap_ge]
  refine integral_mono (hi.sub hj) (integrable_gap_ge hf hg s) fun t => ?_
  have h := gap_triangle x (F.ge (t + s)) (G.ge t)
  unfold gap at h ⊢
  dsimp
  linarith

variable {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N]
variable (f : RankHom L N)

/-- Bound by the mean when a rank prefix bound holds with equality at the top. -/
theorem pair_ind_le_mean {x : N} {h : ℝ}
    (hf : F.L1) (cap : ∀ y, rk (x ⊓ f y) ≤ h * rk y)
    (hx : rk x = h * rk (⊤ : L)) :
    (f.mapScore F).pair (.ind x) ≤ h * F.mean := by
  obtain ⟨hi, e⟩ := pair_ind_by_layer (hf.mapScore f) x
  obtain ⟨hj, d⟩ := mean_by_layer hf
  rw [e, d, ← integral_const_mul]
  refine integral_mono hi (hj.const_mul h) fun t => ?_
  simp only [hx, RankHom.ge_mapScore, mul_sub, mul_ite, mul_zero]
  exact sub_le_sub_right (cap _) _

/-- Bound by call prices when a rank prefix bound holds. -/
theorem pair_ind_le_call {x : N} {h : ℝ}
    (hf : F.L1) (cap : ∀ y, rk (x ⊓ f y) ≤ h * rk y) (s : ℝ) :
    (f.mapScore F).pair (.ind x) - s * rk x ≤ h * callPayoff F.law s := by
  obtain ⟨hi, e⟩ := pair_ind_shift (hf.mapScore f) x s
  rw [e, ← diffLaw_zero, ← integral_gap_ge, ← integral_const_mul]
  refine integral_mono hi ((integrable_gap_ge hf bounded_zero.l2.l1 s).const_mul h) fun t => ?_
  simp only [zero_def, ge_constant, gap, RankHom.ge_mapScore]
  split
  · simpa using rk_mono (inf_le_left (a := x) (b := f (F.ge (t + s))))
  · simpa using cap (F.ge (t + s))

theorem pair_ind_add_le_call (hf : F.L1) (hg : G.L1) (x : L) (s : ℝ) :
    (F + G).pair (.ind x) - s * rk x - G.pair (.ind x) ≤ callPayoff F.law s := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  have e : (F + G).diffLaw G = F.law := by
    rw [(rf.add rg).diffLaw rg, rf.law]
    simp only [add_sub_cancel_right]
  rw [← e]
  exact pair_fall_sub_le_call (hf.add hg) hg x s

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]

/-- Cost of introducing an independent summand. -/
theorem pair_ind_tensor_le (P : IndepPair L M N) {H : Score M}
    (hf : F.L1) (hg : H.L1) (x : N) (s : ℝ) :
    (P.tensor F H).pair (.ind x) - s * rk x - (P.rightHom.mapScore H).pair (.ind x) ≤
      rk (⊤ : M) * callPayoff F.law s := by
  have h := pair_ind_add_le_call (hf.mapScore P.leftHom) (hg.mapScore P.rightHom) x s
  rw [P.leftHom.law_mapScore, callPayoff_smul_measure,
    ENNReal.toReal_ofReal P.leftHom.scale_nonneg] at h
  exact h

end OAI.NumberTheory.Langlands.Score
