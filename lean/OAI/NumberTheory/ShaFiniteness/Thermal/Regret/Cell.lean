module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Slice

/-!
## Cell decomposition and nonnegativity

A cell uses the increment along the sliced cut, not the graded cut.
The latter gives a lower bound by submodularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

namespace Input
variable (D)

def localZ (a z : ℝ) (j : D.Slot) := (z - a * θ p * D.score j) / ρ p

lemma localZ_eq (a z) (j) :
    ρ p * D.localZ a z j = z - a * θ p * D.score j :=
  mul_div_cancel₀ _ (ρ_pos p).ne'

lemma localZ_mono (z) : Monotone (D.localZ 1 z) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (D.score_anti.antitone h)
      (mul_pos one_pos (θ_pos p)).le) _) (ρ_pos p).le

lemma localZ_shift (z j) :
    D.localZ 2 (z + θ p * D.score j) j = D.localZ 1 z j := by
  unfold localZ
  ring

end Input

namespace Frame
variable (r : Frame D)

lemma sum_ribbon (a z) :
    ∑ j, ρ p * r.ribbon j (D.localZ a z j) = r.call a z := by
  unfold ribbon call
  rw [← Finset.mul_sum, ← Read.sum, ← Read.mul]
  refine r.E.congr fun w => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_max_of_nonneg _ _ (ρ_pos p).le,
    mul_sub, D.localZ_eq, mul_zero, Input.switch, Input.R]
  ring_nf

variable (n : ℕ)

/-- Cell regret for one root score slot. -/
def cell (c a : ℝ) (j : D.Slot) (z : ℝ) (x : r.Tan) :=
  ((r.pane n j).slice x).d (r.Q n c a z) + ρ p * r.ribbon j (D.localZ a z j)

lemma sum_cell (c a z x) : ∑ j, r.cell n c a j z x = r.Q n c a z x := by
  unfold cell
  rw [Finset.sum_add_distrib, sum_slice, Q_bot, sum_ribbon, sub_add_cancel]

lemma cell_cont (c a j x) : Continuous (fun z => r.cell n c a j z x) :=
  ((r.Q_cont n c a _).sub (r.Q_cont n c a _)).add
    (continuous_const.mul ((r.ribbon_cont j).comp
      ((continuous_id.sub continuous_const).div_const _)))

lemma d_Q (c a z) (I : Seg r.Tan) :
    I.d (r.Q n c a z) =
      I.d r.h / c - a * θ p * I.d (r.P n none (a*c)) -
      ρ p * I.d (r.voices n c) + z * I.d (r.ν none) := by
  unfold Seg.d Q H
  ring

variable {c a : ℝ}

lemma cell_nn (hc : 0 < c) (ha : 0 < a) (j z x) :
    0 ≤ r.cell n c a j z x := by
  let I := (r.pane n j).graded x
  unfold cell
  refine le_trans ?_ (add_le_add_left ((r.pane n j).graded_d x (r.Q_sub n hc ha z)) _)
  have cp := mul_pos ha hc
  have root : I.d (r.P n none (a*c)) - D.score j * I.d (r.ν none) ≤ 0 :=
    (r.tail_dominates n none cp (D.score j) I).trans
      (((r.pane n j).d_mono (r.tail_mono n none cp _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_root_tail n cp j))
  have ends : I.d (r.voices n c) - D.localZ a z j * I.d (r.ν none) ≤
      r.ribbon j (D.localZ a z j) :=
    (r.tails_dominates n hc _ I).trans
      (((r.pane n j).d_mono (r.tails_mono n hc _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_tails n hc j _))
  have nn : 0 ≤ I.d r.h / c :=
    div_nonneg (sub_nonneg.mpr ((r.h_wall n j.castSucc).trans_le (r.h_nn _))) hc.le
  rw [d_Q]
  change 0 ≤ I.d r.h / c - _ - _ + _ + _
  have := ρ_pos p
  have := θ_pos p
  linear_combination nn + (a * θ p) * root + ρ p * ends +
    I.d (r.ν none) * D.localZ_eq a z j

lemma Q_nn (hc : 0 < c) (ha : 0 < a) (z x) : 0 ≤ r.Q n c a z x :=
  (Finset.sum_nonneg (fun j _ => r.cell_nn n hc ha j z x)).trans_eq (r.sum_cell n c a z x)

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
