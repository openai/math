module

public import OAI.NumberTheory.Langlands.Win.RawFlow
public import OAI.NumberTheory.Langlands.Flow
import OAI.NumberTheory.Langlands.GradingNormal

/-!
# Reading a flow in a room as a raw flow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win.Room

variable {C : Ac.{0}} [Abel C] [Measured C] {X : Win C} {c : Clock X} {r : ℝ}
    (Q : Room c r) {w v : PosReal} {B : Shares}
    (F : (BTWin.system (0 : Q)).Flow w v B)

theorem gap_win (x y : Raw X w) :
    w.val * gap (Q.win w x) (Q.win w y) = gap x y := by
  rw [gap, gap, mul_sub, ← OrderIso.map_inf, len_win, len_win]

private theorem avg_mul (t) (f : B → ℝ) : B.avg (fun i => t * f i) = t * B.avg f := by
  rw [Shares.avg, Shares.avg, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

/-- Raw flow from a flow in a room. -/
def flow : RawFlow X w v B where
  map x := (Q.win v).symm (F.map (B.vec (fun i => Q.win w (x i))))
  mono _ _ h := (Q.win _).symm.monotone (F.map.monotone (fun i => (Q.win _).monotone (h i)))
  length x := by
    rw [Q.len_win_symm, F.map.rk_apply, F.scale, one_mul, B.rk_power]
    have h : (fun i => rk (x i)) = fun i => w.val * rk (Q.win w (x i)) :=
      funext fun i => (Q.len_win w (x i)).symm
    rw [h, avg_mul, ← mul_assoc, div_mul_cancel₀ _ w.property.ne']
    rfl
  total := F.total
  le := F.le
  const_le x := by
    rw [← (Q.win v).le_iff_le, OrderIso.apply_symm_apply, ← c.layer_zero,
        Q.win_layer (Fits.start F.le)]
    exact F.const_le _
  map_edge ht ht' := by
    apply (Q.win v).injective
    rw [OrderIso.apply_symm_apply]
    simp only [Q.win_edge (mul_nonneg v.property.le ht)
        (mul_le_of_le_one_right v.property.le ht'),
      Q.win_edge (mul_nonneg w.property.le ht) (mul_le_of_le_one_right w.property.le ht')]
    exact F.pref _

theorem win_flow (x) :
    Q.win v ((Q.flow F).map x) = F.map (B.vec fun i => Q.win w (x i)) :=
  (Q.win v).apply_symm_apply _

end OAI.NumberTheory.Langlands.Win.Room
