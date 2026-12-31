module

public import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic
public import OAI.NumberTheory.Langlands.Win.Limit.WinLimit
public import OAI.NumberTheory.Langlands.BTLimit

/-!
# BT limits from window limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win.Limit

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : Ac.{0}} [Abel D] [Measured D]
  {U : UFrame I} {X : ∀ i, Win (C i)} {k : I → ℝ} {Y : Win D}
  (L : Limit U X k Y) {c : ∀ i, Clock (X i)} {p : Clock Y}
  {r : I → ℝ} {s : ℝ}
  (P : ∀ i, Room (c i) (r i)) (Q : Room p s)

/-- Rank limit on BT windows. -/
def win (w : PosReal) : RankLimit U (fun i => BTWin (0 : P i) w) k (BTWin (0 : Q) w) where
  toFun x := Q.win w (L.seg 0 w (fun i => ((P i).win w).symm (x i)))
  map_sup' x y := by
    rw [← map_sup, ← map_sup]
    congr 2
    exact funext fun i => map_sup _ _ _
  map_inf' x y := by
    rw [← map_inf, ← map_inf]
    congr 2
    exact funext fun i => map_inf _ _ _
  map_top' := by
    simp only [Pi.top_apply, map_top]
    exact (congrArg _ (map_top (L.seg 0 w))).trans (map_top _)
  map_bot' := by
    simp only [Pi.bot_apply, map_bot]
    exact (congrArg _ (map_bot (L.seg 0 w))).trans (map_bot _)
  nonneg := (L.seg 0 w).nonneg
  tendsto_rk' x := by
    have h := (L.seg 0 w).tendsto_rk (fun i => ((P i).win w).symm (x i))
    simp only [Room.len_win_symm, mul_left_comm (k _)] at h
    rw [← Q.len_win w] at h
    simpa only [inv_mul_cancel_left₀ w.property.ne'] using h.const_mul w.val⁻¹

theorem win_apply (w : PosReal) (x) :
    L.win P Q w x = Q.win w (L.seg 0 w (fun i => ((P i).win w).symm (x i))) := rfl

theorem win_win (w : PosReal) (V : ∀ i, Sb (X i 0 w)) :
    L.win P Q w (fun i => (P i).win w (V i)) = Q.win w (L.seg 0 w V) := by
  simp only [win_apply, OrderIso.symm_apply_apply]

theorem win_surjective (w : PosReal) (h : Function.Surjective (L.seg 0 w)) :
    Function.Surjective (L.win P Q w) := by
  intro y
  obtain ⟨V, rfl⟩ := (Q.win w).surjective y
  obtain ⟨x, rfl⟩ := h V
  exact ⟨_, L.win_win _ _ _ _⟩

/-- Bounded room limit. -/
def btLimit (hc : L.Clocks c p) : BTLimit U (fun i => (0 : P i)) k (0 : Q) where
  win := L.win P Q
  layer_win {w a v} h x := by
    have hl : 0 ≤ 0+a := by simpa using h.nonneg
    have hr : v.val+a ≤ w := by rw [add_comm]; exact h.end_le
    rw [win_apply, win_apply, Q.layer_win_eq_iff h, hc, L.pull_seg le_rfl hr,
      L.push_seg hl le_rfl]
    refine congrArg _ (funext fun i => ((P i).layer_win_eq_iff h _ _).mp ?_)
    rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

end OAI.NumberTheory.Langlands.Win.Limit
