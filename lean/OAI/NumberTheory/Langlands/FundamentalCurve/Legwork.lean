module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactProofLevels
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.LegLie
public import OAI.NumberTheory.Langlands.FundamentalCurve.GhostJet
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Lie-level splitting, and horizontal package
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

namespace Tower.Level

theorem packet_lie
    [LevelSourceAPI] [JetLevelAPI] [SlotMoverAPI] [BandAPI] [IntervalAPI]
    [HaveSpectrum] [BraidPrepTheory]
    {B : Base} [B.Valid] [B.R.Ambient]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r} {t : Tape B.P r} (q : LieQuotient T.K) (l : t.Label q.G)
    (h : (lie q).IsTape l) :
    (lie q).PacketLaws l := by
  have p := h.contact_partial
  apply p.complete h.lie_depth_inputs.fills
  intro x w A E pa pe wd hd
  have hw := (add_nonneg A.mass_nonneg E.mass_nonneg).trans wd.le
  have empty (A : Profile q.G) (h0 : ¬0 < A.mass) :
      (lie q).tanKernel x l w A = ⊤ := by
    apply eq_of_le_of_rk_ge le_top
    rw [p.rk_tanKernel _ hw, Sb.rk_top]
    have he : A.mass = 0 := le_antisymm (not_lt.mp h0) A.mass_nonneg
    change (t.T w).rank ≤ _
    simpa [he, min_eq_right hw, sub_nonpos] using (p.codim w hw A).le
  by_cases ma : 0 < A.mass
  swap; · rw [empty A ma, top_sup_eq]
  by_cases me : 0 < E.mass
  swap; · rw [empty E me, sup_top_eq]
  have ha : l.BroadOK w A :=
    ⟨pa.reg, (le_add_of_nonneg_right E.mass_nonneg).trans_lt wd⟩
  have he : l.BroadOK w E :=
    ⟨pe.reg, (le_add_of_nonneg_left A.mass_nonneg).trans_lt wd⟩
  have hd' : l.BroadOK w (A ⊔ E) :=
    ⟨⟨h.prep_braid.sup pa.1 pe.1,
      (pa.2.sup pe.2).lowerSemicontinuous⟩, (A.mass_sup_le_add E).trans_lt wd⟩
  have c := h.contact_slots
  have j := c.slotJets
  have sh := j.horiz false (by simp)
  have n : WireClass.all.OK (t.T w) := h.tape.neutral hw
  have g := (BandAPI.band c (fun _ => h.firm)).eval_vanish j.ambient sh.toValid
    (j.exactJet sh sh.toValid) (c.moverLaws sh sh.toValid le_rfl)
    ⟨h.contact_slot_ok ha, h.contact_slot_ok hd', le_sup_left⟩
    ⟨h.contact_slot_ok he, h.contact_slot_ok hd', le_sup_right⟩
    n hd'.wide ma me x hd
  have gt := ((h.record_clash ha he n).tan x).symm.trans g
  apply eq_of_le_of_rk_ge le_top
  rw [Sb.rk_top]
  exact sub_nonpos.mp gt.le

end Tower.Level

namespace Contact

open ArithmeticIntersections Arith Tower.Level

theorem legwork [HaveCanSpec] [HaveTiltTrick]
    [LevelSourceAPI] [JetLevelAPI] [SlotMoverAPI] [BandAPI] [IntervalAPI]
    [HaveSpectrum] [BraidPrepTheory] [EvalGapKit]
    [HaveWindow] [HaveStabilizers] [ContactTheory] [HaveAtlas] [HaveSC]
    [HaveCylRules] [RankQuotients.{0}] [EvalRank] [TangentAPI]
    (total : ∀ B : Base, B.R.TotalOnKit)
    (slope : ∀ B : Base, B.R.SlopeTensor) :
    Legwork := by
  have : Windows :=
    { specContact := by intros; infer_instance
      ratWindows := by intros B _ v a b A p hp; exact v.canSpec.sp_eq_spRat a b hp
      packet := fun h => lift_packet packet_lie h
      bridge := fun h => h.contact_bridge (by intros; infer_instance) }
  have : LieTools := { lie := fun h => h.lie_depth_inputs }
  have := pull
  exact { total := fun _ _ => total _
          slope := fun _ _ => slope _ }

end Contact

end OAI.NumberTheory.Langlands.FundamentalCurve
