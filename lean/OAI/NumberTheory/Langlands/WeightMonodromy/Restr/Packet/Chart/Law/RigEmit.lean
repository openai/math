module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartRig
import OAI.NumberTheory.Langlands.Compress.Tag
import OAI.NumberTheory.Langlands.AR.Maps

/-! # Emission trace for non-addressed places -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart.Law
open scoped Ac

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {L : Panel.Law Ω} {C : Chart A}

lemma send_zero_monic (h : C.Law) (hd : 0 ≤ D) :
    (A.ar.gen.map (C.send 0)).Monic := by
  obtain ⟨a,ha,ea,e⟩ := h.head (.zero hd)
  have T : A.comp.Tag ⊥ (A.ar.gen.map (C.send 0)).ker :=
    ⟨a, ha, by rw [ea]; simp [Fold.Desk.digits], e.symm⟩
  rw [Mor.monic_iff_ker]
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [T.rank, Sb.rk_bot, Sb.rk_bot]

lemma rig_emit (h : C.Law) (hA : A.Good L) {x}
    (g : FitsCut D (r.node D x)) {v : r.V} (hv : r.world.addr v = none) (w J a b) :
    (((C.rig.kit.loc v).emit 0 w J x).seg a b).range =
      ((A.ar.winAt v.val a b).map (C.send (r.node D x))).push
        (A.ar.sp v.val (A.pad (J.profile w)) a b) := by
  change ((A.ar.flash v.val (C.mark (r.spur D v 0) (J.profile w))
    (C.proj _ (r.node D x))).seg a b).range = _
  rw [Request.spur_none hv, A.ar.flash_range, mark,
    (hA.tower.flat 0).sp_push (h.send_zero_monic hA.width.le), ← Mor.seq_push,
    ← AF.map_seq, h.send_proj (.zero hA.width.le) g g.nonneg]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart.Law
