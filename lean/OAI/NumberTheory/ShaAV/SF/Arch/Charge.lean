module

public import OAI.NumberTheory.ShaAV.SF.Arch.DescentData
import OAI.NumberTheory.ShaFiniteness.Arch.ChargeStep

/- Modified from ShaFiniteness.Arch.Charge; see also credits in ShaFiniteness. -/

/-!
# Step charge bound for formal tests
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits Jets OAI.NumberTheory.HeckeWeil.AR ParamV

lemma chargeV [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : Square D.script}
    (t : Tape S) [t.Valid] (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
    {M : Type} (l : LayoutV u M) :
    StepChargeV t J W l := by
  intro i β axis z hz cz fz z' R
  have hc : InCap (-(C0+r0)) C0 ((blocksV t W).add z (fullV u)) := by
    refine Blocks.mix_cap _ fun k => (cz.shift (tilt _ k)).mono ?_ ?_
    · linarith only [tilt_large k]
    · linarith only [tilt_nonpos k]
  have h := W.testO_flow J i axis l β
  rw [mul_add, ← add_assoc]
  refine (t.spread_ht_step W.coarseProbe h.good ((W.testO_eligible ..).act t)
    (fun k => mul_nonpos_of_nonneg_of_nonpos (fund_posV u W.pos).le (tilt_nonpos k))
    (show 0 ≤ fundV u s * blurV u by money only [W.pos]) ?_ hz fz (by money only) hc).trans
      (add_le_add le_rfl ?_)
  · intro p q y hy
    rw [mul_sub]
    exact h.cost (not_lt.mp (fun hk => hy (h.zero hk)))
  · rw [sub_neg_eq_add]
    money only [W.pos]

end OAI.NumberTheory.ShaFiniteness.Arch
