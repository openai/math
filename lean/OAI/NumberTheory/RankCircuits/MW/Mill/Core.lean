/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Run
public import OAI.NumberTheory.RankCircuits.MW.Mill.Stairs

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
open Tally Book Book.Label IPred
variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj}

namespace Mill

open scoped Bounds
set_option linter.unusedSectionVars false

variable (z : Mill B X)

/-- Source score, corrected. -/
def score (t : G.R) (D : z.V.Sub) :=
  z.R D + t * z.L D
@[legal] theorem legal_score : Legal z.score := by unfold score; legal

/-- Output of imposing at sheet j. -/
def send (U : X.Sub) (j : z.J) (D : z.V.Sub) (P : IPred z.I) (α : z.Ω) :=
  (z.f j).pass (z.run D P α) U
@[legal] theorem legal_send : Legal z.send := by unfold send; legal

/-- Rebate from paying sampled fee instead of mean. -/
def rebate (j : z.J) (i : z.I) (α : z.Ω) (Y : X.Sub) :=
  avg (fun k => z.fee i k Y) - z.fee i (z.turn j (α i)) Y
@[legal] theorem legal_rebate : Legal z.rebate := by unfold rebate; legal

variable [z.Good]

theorem cheap_send {D U} (u : z.a.Cheap U) (d : z.s.Cheap D)
    (j P α) : z.a.Cheap (z.send U j D P α) :=
  (z.source.cut z.base (Good.core j) (z.cheap_run d P α) u).2


theorem send_len (U j D P α) :
    B.len (z.send U j D P α) - B.len U =
    B.len (z.run D P α) - B.len (z.run ((z.f j).stop D U) P α) := by
  rw [run_stop,send]
  cash only [B.len_stop_pass (z.f j) (z.run D P α) U]

theorem rebate_lip (j i α) {Y Y'} (y : z.a.Cheap Y) (y' : z.a.Cheap Y') (h : Y ≤ Y') :
    z.rebate j i α Y - z.rebate j i α Y' ≤ₐ[B.r]
      z.r i / z.T * (B.len Y' - B.len Y) := by
  unfold rebate fee
  focus_sum
  intro k
  have l := (Good.drop i (z.turn j (α i))).lip (z.opp i) y' y
  rw [leak_inf, inf_eq_right.mpr h] at l
  trop only [l,pen_mono (a:=z.a) (b:=z.edge i k) (V:=z.opp i) h]

theorem rebate_zero (j i) (Y : z.Ω → X.Sub) (h : ∀ α k, Y (replace α i k) = Y α)
    (ly : Legal Y := by legal) :
    avg (fun α => z.rebate j i α (Y α)) = 0 := by
  rw [resample i (fun α => z.rebate j i α (Y α))]
  focus_sum
  intro α
  simp only [rebate,h,replace_here]
  tally_cash only [avg_perm (z.turn j) (Good.turn_perm j) (fun k => z.fee i k (Y α))]


theorem rebate_cost (j i) {D U} (u : z.a.Cheap U) (d : z.s.Cheap D) :
    avg (fun α => z.rebate j i α (z.send U j D fullP α) - z.rebate j i α U)
      ≤ₐ[B.r]
    z.r i / z.T * z.K i D - z.r i / z.T * z.K i ((z.f j).stop D U) := by
  have zero := z.rebate_zero j i (z.send U j D (skip i)) (fun α k => by
    simp [send,z.run_replace _ _ _ _ _ (not_skip i)])
  calc
    _ = avg (fun α => z.rebate j i α (z.send U j D fullP α) -
        z.rebate j i α (z.send U j D (skip i) α)) := by
      tally_cash only [zero,z.rebate_zero j i (fun _ => U) (fun _ _ => rfl)]
    _ ≤ₐ[B.r] _ := by
      unfold K L
      rw [← mul_sub]
      focus_sum
      intro α
      apply (z.rebate_lip j i α (z.cheap_send u d ..) (z.cheap_send u d ..)
        (sup_le_sup ((z.f j).image_mono (z.run_full ..)) le_rfl)).trans
      refine AlmostLE.of_le (le_of_eq ?_)
      congr 1
      cash only [z.send_len U j D fullP α, z.send_len U j D (skip i) α]


theorem sheet_step {t D U} (best : z.Best t U) (u : z.a.Cheap U) (d : z.s.Cheap D)
    (j : z.J) (α : z.Ω) :
    z.s.d (z.run D fullP α) - z.s.d (z.run ((z.f j).stop D U) fullP α) +
      t * (B.len (z.run D fullP α) - B.len (z.run ((z.f j).stop D U) fullP α))
      ≤ₐ[B.r]
    Scale.sum (fun i => z.rebate j i α (z.send U j D fullP α) - z.rebate j i α U) := by
  let Y := z.send U j D fullP α
  have step :
      z.s.d (z.run D fullP α) - z.s.d (z.run ((z.f j).stop D U) fullP α) ≤ₐ[B.r]
        z.a.d Y - z.a.d U -
        Scale.sum (fun i => z.fee i (z.turn j (α i)) Y - z.fee i (z.turn j (α i)) U) := by
    rw [z.run_stop]
    exact Batch.step z.I_mod
      (Good.batch_records (fun i => z.turn j (α i)) (by legal)) (Good.core j)
      _ U z.opp (z.cheap_send u d ..)
      (fun i => Good.test i j _ _ (z.run_image _ _ _ _ (by simp)))
  rw [← z.send_len, mul_sub]
  tally_trop +zetaDelta only [step,best Y] unfold [value,bid,rebate]


theorem score_stop {t D U} (best : z.Best t U) (u : z.a.Cheap U) (d : z.s.Cheap D)
    (j : z.J) :
    z.score t D ≤ₐ[B.r] z.score t ((z.f j).stop D U) := by
  have h : avg (fun α => Scale.sum (fun i =>
        z.rebate j i α (z.send U j D fullP α) - z.rebate j i α U)) ≤ₐ[B.r]
      z.corr D - z.corr ((z.f j).stop D U) := by
    have := z.I_mod
    unfold corr
    focus_sum +swap [Scale.sum (I:=z.I)]
    exact fun i => z.rebate_cost j i u d
  tally_trop +ring only [h,summed[avg] (z.sheet_step best u d j)] unfold [score, R, L]

theorem sweep {t U V} (best : z.Best t U) (u : z.a.Cheap U) (v : z.a.Cheap V)
    (h : U ≤ V) :
    z.score t (z.focus V) ≤ₐ[B.r] z.score t (z.focus U) := by
  have := z.J_mod
  have sw : z.score t (z.focus V) - z.score t (z.focus U) ≤ₐ[B.r] 0 := by
    rw [← inf_eq_right.mpr (z.focus_mono h),
      focus.eq_def z U, ← meet_telescope (z.score t) (fun j => (z.f j).preimage U)]
    focus_sum
    intro j
    have d : z.s.Cheap (z.focus V ⊓ strip (fun k => (z.f k).preimage U) (past j)) :=
      z.source.inf (z.cheap_focus v) (cheap_strip z.source z.J_mod
        (fun k => z.source.preimage z.base (Good.core k) u) _)
    rw [← Hom.stop]
    trop only [z.score_stop best u d j]
  trop only [sw]

end Mill
end OAI.NumberTheory.RankCircuits.MW
