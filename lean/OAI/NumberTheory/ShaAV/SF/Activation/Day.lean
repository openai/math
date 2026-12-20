module

public import OAI.NumberTheory.ShaAV.SF.Activation.Screen
public import OAI.NumberTheory.ShaAV.SF.Activation.Show
public import OAI.NumberTheory.ShaAV.SF.Activation.Dawn
public import OAI.NumberTheory.ShaFiniteness.FS.Charged
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit

/- Modified from ShaFiniteness.Activation.Day; see also credits in ShaFiniteness. -/

/-!
# The charged Eye
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV
open OAI.NumberTheory.RankCircuits EC

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

lemma honors {T : d.script.Bop} (ht : T.Rat) (hs : T.Safe c.l.safe) (z) :
    c.S.Honors c.dose.hist z T := by
  intro m hm σ _
  have h : c.dose.hist.On (c.S.tape.Stable (T σ)) := by
    refine (c.S.on_charges ..).mpr fun v i => ?_
    refine c.stable_of_act (ht σ) (hs σ) (fun g hg => ?_) _
    rw [Meter.act, c.S.action]
    exact c.fixed hg v
  exact h m hm

omit [TapeTheory] [FlagTheory] in
/-- Sufficiency of precision for the charged screen, and for shifting
through the p-window across a vertical charge gap. -/
lemma lo_large (q : ℚ) {a : ℝ} (ha : 8 * scale q * u.P ≤ a) :
    u.P ≤ (actSlot q).lo d.arena.p a := by
  rw [(actSlot q).lo_pos _ (show 0 ≤ a by money only [ha]),
    le_sub_iff_add_le, le_div_iff₀ (actSlot q).pos']
  have he : (actSlot q).err d.arena.p = Real.log d.arena.p.val := by
    rw [OAI.NumberTheory.RankCircuits.Square.Stamp.err, actSlot_t, actSlot_a,
      mul_div_cancel_left₀ _ (scale_pos _).ne']
  rw [he]
  apply le_trans (mul_le_mul (add_le_add le_rfl d.arena.p_small) (actSlot q).b_le
    (actSlot q).pos'.le (show 0 ≤ u.P + 2 * u.P by money))
  rw [actSlot_a]
  exact le_trans (by money) ha

variable (w : FinEmb d.K d.arena.p)

def day : c.P.Eye where
  family := c.S.bases c.dose.hist c.slot
  v := ⟨_,w⟩
  depth := u.P
  precision := 10 * scale c.q * u.P
  safe := c.l.safe
  depth_nn := u.P_pos.le
  precision_nn := by money
  power := fun _ hx =>
    Tower.Lat.down_anti _ (lo_large c.q (by money))
      ((c.dose.valid.plate c.slot).pow_lo ⟨_,w⟩ _ hx)
  sends h :=
    c.dose.valid.current.sends_bases_unram c.slot h.rat (c.honors h.rat h.safe _)
      d.arena.unram h.integral

lemma iris_day (x : c.Flag) : (c.day w).iris x = c.screen w x := rfl

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
