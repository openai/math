module

public import OAI.NumberTheory.Langlands.NFlag.Distance
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.AbelArray
public import OAI.NumberTheory.Langlands.SeedTransport
import OAI.NumberTheory.Langlands.RankedScoreGrid
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From discrete flags to real scores
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open MeasureTheory

variable {L : Type*} [CompleteLattice L]
  {n m : ℕ} (F : NFlag n L) (G : NFlag m L)
  {R : ℝ} (hR : 0 < R)

/-- Score divided by R. -/
def scoreDiv (hR : 0 < R) : Score L where
  ge t := F.ge ⌈t * R⌉₊
  ge_eq t := by
    apply le_antisymm
    · exact le_iInf₂ fun _ h => F.anti (Nat.ceil_mono
        (mul_le_mul_of_nonneg_right h.le hR.le))
    · generalize he : ⌈t * R⌉₊ = k
      cases k with
      | zero => simp
      | succ k =>
        have hk : (k:ℝ) / R < t :=
          (div_lt_iff₀ hR).mpr (Nat.lt_ceil.mp (by omega))
        obtain ⟨s,hl,hu⟩ := exists_between hk
        exact iInf₂_le_of_le s hu (F.anti (Nat.lt_ceil.mpr ((div_lt_iff₀ hR).mp hl)))
  iSup_ge_eq_top := top_unique <| le_iSup_of_le 0 (by simp)
  iInf_ge_eq_bot := bot_unique <| iInf_le_of_le (((n+1:ℕ):ℝ)/R)
    (by rw [div_mul_cancel₀ _ hR.ne', Nat.ceil_natCast, at_end])

@[simp] theorem ge_scoreDiv (t) : (F.scoreDiv hR).ge t = F.ge ⌈t * R⌉₊ := rfl

theorem inRange_scoreDiv {a b : ℝ} (ha : a ≤ 0) (hb : n ≤ b * R) :
    (F.scoreDiv hR).InRange a b := by
  constructor
  · intro t
    rw [Score.ge_constant, ge_scoreDiv]
    split
    next ht =>
      rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (ht.trans ha) hR.le), at_zero]
    · exact bot_le
  · intro t
    rw [Score.ge_constant, ge_scoreDiv]
    split
    · exact le_top
    next ht => rw [F.ge_eq_bot <| Nat.lt_ceil.mpr
      (hb.trans_lt (mul_lt_mul_of_pos_right (not_le.mp ht) hR))]

variable [Ranked L] [CutOK L]

open Finset

def jointDiv (R : ℝ) : Measure (ℝ × ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
    (F.cell G i j).toNNReal • Measure.dirac ((i:ℝ)/R, (j:ℝ)/R)

omit [CutOK L] in
instance : IsFiniteMeasure (F.jointDiv G R) := by
  unfold jointDiv
  infer_instance

omit [CutOK L] in
theorem integral_jointDiv (R : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂(F.jointDiv G R) = F.eval G (fun i j => f ((i:ℝ)/R,(j:ℝ)/R)) := by
  have hint (i j : ℕ) : Integrable f
      ((F.cell G i j).toNNReal • Measure.dirac ((i:ℝ)/R, (j:ℝ)/R)) :=
    (integrable_dirac (by simp)).smul_measure_nnreal
  rw [jointDiv, integral_finsetSum_measure (fun i _ =>
    integrable_finsetSum_measure.mpr (fun j _ => hint i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hint i j)]
  refine sum_congr rfl fun j _ => ?_
  simp [integral_smul_nnreal_measure, NNReal.smul_def, cell_nonneg]

theorem pairLaw_scoreDiv :
    (F.scoreDiv hR).pairLaw (G.scoreDiv hR) = F.jointDiv G R := by
  refine Score.pairLaw_unique _ _ ⟨inferInstance, fun s t => ?_⟩
  have hh := F.integral_jointDiv G R
    ((Set.Ici s ×ˢ Set.Ici t).indicator (fun _ => 1))
  rw [integral_indicator (measurableSet_Ici.prod measurableSet_Ici),
      setIntegral_const, smul_eq_mul, mul_one] at hh
  rw [hh]
  have he := F.eval_tail G ⌈s*R⌉₊ ⌈t*R⌉₊
  simpa [Set.indicator, le_div_iff₀ hR, Nat.ceil_le, mass] using he

theorem d2_scoreDiv :
    (F.scoreDiv hR).d2 (G.scoreDiv hR) = F.d2 G / R := by
  rw [Score.d2, pairLaw_scoreDiv, integral_jointDiv]
  simp only [← sub_div, div_pow]
  simp_rw [div_eq_inv_mul]
  rw [eval_mul, eval_sq_sub, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.sqrt_sq hR.le]
  rfl

theorem d1_scoreDiv (H : NFlag n L) :
    (F.scoreDiv hR).d1 (H.scoreDiv hR) = F.d1 H / R := by
  rw [Score.d1, pairLaw_scoreDiv, integral_jointDiv]
  simp only [← sub_div, abs_div, abs_of_pos hR]
  simp_rw [div_eq_inv_mul]
  rw [eval_mul, eval_abs_sub]

end OAI.NumberTheory.Langlands.NFlag

namespace OAI.NumberTheory.Langlands.NFlag

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {n m : ℕ} {X : C} {I J K : Type*} [Finite I] [Finite J] [Finite K]
  {R : ℝ}

theorem nd2_scoreDiv (F : NFlag n (Sb X)) (G : NFlag m (Sb X)) (h : 0 < R) :
    (F.scoreDiv h).nd2 (G.scoreDiv h) = F.rms G / R := by
  rw [Score.nd2, d2_scoreDiv, rms, Sb.rk_top, div_right_comm]

variable (F : NFlag n (Sb (copies I X))) (h : 0 < R)

theorem tile_scoreDiv (e : K ≃ J × I) : (F.scoreDiv h).tile e = (F.tile e).scoreDiv h :=
  Score.ext (funext fun _ => rfl)

theorem replicate_scoreDiv :
    (F.scoreDiv h).replicate J = (F.replicate J).scoreDiv h :=
  tile_scoreDiv ..

theorem switch_scoreDiv :
    (F.scoreDiv h).switch = F.switchRms / R := by
  rw [Score.switch, replicate_scoreDiv, tile_scoreDiv, nd2_scoreDiv, switchRms, other_eq_tile]

theorem act_scoreDiv [QLinear C] (u : MatIso I J) :
    u.act (F.scoreDiv h) = (F.along (u.iso X)).scoreDiv h :=
  Score.ext (funext fun _ => rfl)

end OAI.NumberTheory.Langlands.NFlag
