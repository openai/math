/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Junction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter.Span

open Growth NSA Tally HX HX.Obj
open scoped Classical

set_option synthInstance.maxSize 4096


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {r : ℝˢ}
variable (s : Span G (-r) r) (Y X : V.Flag)

theorem step_square : (s.clamp Y X).nd Y ^ 2 ≤ G.res r ^ 2 * V.unitView.mass := by
  unfold clamp upper lower Flag.nd
  rw [Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,Flag.unitPt_shift,G.res_neg]
  flat X.unitPt Y.unitPt
  cash only [s.res_nonneg]

theorem step : (s.clamp Y X).nd Y ≤ G.res r := by
  cash only [s.step_square Y X,s.res_nonneg,V.mass_unitView_le]

/-- Prize at X vanishes. -/
theorem scatter :
    ((s.clamp Y X).nd X ^ 2 - Y.nd X ^ 2 + (s.clamp Y X).nd Y ^ 2)/2 +
      G.res r * X.nd₁ (s.clamp Y X) = 0 := by
  unfold clamp upper lower Flag.nd Flag.nd₁
  rw [Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,Flag.unitPt_shift,G.res_neg]
  flat X.unitPt Y.unitPt
  cash only [s.res_nonneg]

private theorem stable {g : Scale} {A : Arena g} {V : A.Obj} (Y X Z T : V.Pt) (r : g.R) :
    ((X ⊓ Y.shift r) ⊔ Y.shift (-r)).d ((T ⊓ Z.shift r) ⊔ Z.shift (-r)) ≤
      X.d T + 2 * Y.d Z := by
  have a := Arena.Pt.d_sort X (Y.shift r) T (Z.shift r)
  have b := Arena.Pt.d_sort (X ⊓ Y.shift r) (Y.shift (-r)) (T ⊓ Z.shift r) (Z.shift (-r))
  rw [Arena.Pt.d_shift_shift] at a b
  cash

theorem clamp_move (Z T : V.Flag) :
    (s.clamp Y X).nd (s.clamp Z T) ≤ X.nd T + 2 * Y.nd Z := by
  unfold clamp upper lower Flag.nd
  simp only [Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,G.res_neg]
  exact stable ..

include s in theorem huber_move (T : V.Flag) :
    huber X Y (G.res r) - huber T Y (G.res r) ≤ 3 * G.res r * X.nd T := by
  have a : s.area (fun t => X.nowe Y (-s.clock t)) -
           s.area (fun t => T.nowe Y (-s.clock t)) ≤
           s.area (fun _ => X.nd T) := by
    focus_sum; intro t
    have h := Flag.abs_nowe_sub X Y T Y (-s.clock t)
    rw [Flag.nd₁_self,add_zero] at h
    exact (le_abs_self _).trans (h.trans (X.nd₁_le_nd T))
  rw [s.huber_strip,s.huber_strip,s.area_const,G.res_neg] at a
  have p := s.res_nonneg
  linear_combination a + G.res r * ((neg_le_abs _).trans
    ((X.abs_ntr_sub_le_nd₁ T).trans (X.nd₁_le_nd T)))

end OAI.NumberTheory.RankCircuits.SQ.Meter.Span

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open Growth NSA SQ.Meter

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

theorem Nudged.nd_step {X Y : V.Flag} {r : ℝˢ} (n : X.Nudged Y r)
    (nn : 0 ≤ r) (m : G.Mod r) : X.nd Y ≤ G.res r := by
  let s : Span G (-r) r := ⟨by cash,m.neg,m⟩
  rw [← s.clamp_of n]
  exact s.step Y X

theorem Nudged.ntail_stop {X Y : V.Flag} {r : ℝˢ} (n : X.Nudged Y r) (m : G.Mod r) :
    X.ntail Y (-G.res r) = 0 := by
  rw [ntail,Arena.Pt.tail_eq_zero]
  simpa only [unitPt_shift,G.res_neg] using unitPt_mono (n.shift_le m)

/-- Four-point bound in ambient values. -/
theorem nd_square_diff_val (X Y Z T : V.Flag) :
    ((X.nd Z).val ^ 2 - (Y.nd Z).val ^ 2) / 2 ≤
    ((X.nd T).val ^ 2 - (Y.nd T).val ^ 2) / 2 + (X.nd Y).val * (Z.nd T).val := by
  suffices
      (X.nd Z ^ 2 - Y.nd Z ^ 2)/2 ≤ (X.nd T ^ 2 - Y.nd T ^ 2)/2 + X.nd Y * Z.nd T by
    xrtrop only [this]
  rw [nd_sq_npair, nd_sq_npair, nd_sq_npair, nd_sq_npair]
  linear_combination ((neg_le_abs _).trans (X.abs_npair_diff Y Z T))

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
