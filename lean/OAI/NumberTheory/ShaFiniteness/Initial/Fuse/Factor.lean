module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Bars
public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Picture

/-!
Factor evaluated bars through sufficiently deep digits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} (S : Square D)
variable {s : S.menu} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

/-- Fixing slot bundles to width zero. -/
abbrev still (s) := (S.slot s).can 0

theorem still_spec (s w u) :
    (S.V w).Spec (S.still s) (S.ev s w) u (S.hotEval u s w) :=
  ⟨((S.slot s).sync_id u w 0).comp (S.ev_spec s w u).sync, (S.ev_spec s w u).sends⟩

theorem still_rational (s w) :
    (S.V w).Rational (S.still s) (S.ev s w) :=
  ((S.slot s).rational_id w 0).comp (S.integral_ev s w).rational

abbrev beam (u s w) := (S.still_spec s w u).bar

variable [TapeTheory]

theorem digit_spec (u : FinPlace D.K) (d w) :
    (S.V w).Spec (S.V d) (S.tape.digit u.1 d w) u (S.hotDigit S.tape u d w) :=
  Integral.specialize (S.tape.digit_integral u.1 d w) u

abbrev tick (u d w) := (S.digit_spec u d w).bar

theorem tick_image (u d) {X} (hx : (S.V w).Neutral X) (hr : 0 ≤ r) :
    (S.V d).trace u r ((S.tape.digit u.1 d w).map X) =
      (S.tick u d w r).map ((S.V w).trace u r X) :=
  (S.neutral w).trace_map (S.neutral d) (S.tape.digit_integral ..) (S.digit_spec ..) hx hr

theorem tick_ker_le (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d) (w) :
    (S.tick u d w r).ker ≤ (S.beam u s w r).ker := by
  have h := D.good_pow u.1 hd
  have k := D.wc_pow u.1 hd (sub_add_cancel w d).le
  have ts := S.send_spec h k u
  rw [tick, ← (S.neutral w).trace_ker (S.neutral d) (S.tape.digit_integral ..) _ hr,
    S.tape.digit_ker u.1 hd w, (S.neutral _).trace_range (S.neutral w) (S.integral_send h k) ts hr]
  have e : (S.beam u s w r).comp (ts.bar r) = 0 := by
    rw [beam, ← Spec.bar_comp]
    apply Spec.bar_zero
    change ((S.hotEv s w u).comp _).Sends _ _
    rw [S.hotEv_send s h k u]
    exact fun _ hx => Lat.down_anti _ hlo
      ((S.slot s).pow_lo u d ((S.ev_spec s _ u).sends hx))
  intro _ hx
  obtain ⟨x, rfl⟩ := Obj.Hom.mem_range.mp hx
  exact Obj.Hom.mem_ker.mpr (DFunLike.congr_fun e x)

omit [TapeTheory] in
private theorem beam_prefix (u s) (hw : w ≤ w') (r) :
    (S.beam u s w' r).comp ((S.send_spec Op.good_one (D.wc_one hw) u).bar r)
      = S.beam u s w r := by
  rw [beam, ← Spec.bar_comp]
  exact Spec.bar_eq _ _ (S.ev_send_one s hw) _

theorem beam_tick (hd : 0 ≤ d) (hr : 0 ≤ r) (hlo : r ≤ s.val.lo u.1 d) (w) :
    (S.beam u s d r).comp (S.tick u d w r) = S.beam u s w r := by
  rcases le_total w d with hw|hw
  · have e : S.tick u d w r = (S.send_spec Op.good_one (D.wc_one hw) u).bar r := by
      refine (S.digit_spec ..).bar_eq _ ?_ r
      rw [← S.tape.digit_prefix u.1 d hw, S.tape.digit_self]
      rfl
    rw [e, S.beam_prefix u s hw]
  · let P := (S.send_spec Op.good_one (D.wc_one hw) u).bar r
    have e : (S.tick u d w r).comp P = ((S.V d).bar u r).id := by
      unfold P tick
      rw [← Spec.bar_comp, ← Bundle.bar_id]
      exact Spec.bar_eq _ _ ((S.tape.digit_prefix u.1 d hw).trans (S.tape.digit_self u.1 d)) _
    rw [← S.beam_prefix u s hw]
    refine Obj.Hom.ext fun x => ?_
    have h : P (S.tick u d w r x) - x ∈ (S.tick u d w r).ker := by
      rw [Obj.Hom.mem_ker, map_sub, sub_eq_zero]
      exact DFunLike.congr_fun e _
    have k := S.tick_ker_le hd hr hlo w h
    rw [Obj.Hom.mem_ker, map_sub, sub_eq_zero] at k
    exact k

end OAI.NumberTheory.ShaFiniteness.Square
