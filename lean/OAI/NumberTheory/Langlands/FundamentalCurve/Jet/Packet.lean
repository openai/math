module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.Mor.QuotIsoRank

/-!
# P1 kernel properties on ports
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}

variable [LengthComplete R.G]

theorem packet (h : Setup l m) : PacketLaws l := by
  have kernels {p : Port L} {w} (hw : p.Valid w) : Tape.IsKernel (p.F l w) t.mult := by
    cases p with
    | tape => exact h.label.kernel_laws h.tape hw
    | slot B => exact (h.label.slot_laws h.tape B w).toIsKernel
  have rk' {p : Port L} {w f} (hf : p.Fits w f) :
      rk (⊤ : (p.S t w).Cut) - rk (p.F l w f) = t.mult * f.mass := by
    cases p with
    | slot B => exact (h.label.slot_laws h.tape B w).rank_fit hf
    | tape =>
      have hw : 0 ≤ w := hf.valid
      change rk (⊤ : (t.T w).Cut) - rk ((jetSource l).ker w f) = _
      rw [h.tape.rk_T hw, h.good.rk_ker hw, max_eq_left (sub_nonneg.mpr hf)]
      change t.mult * w - t.mult * (w - f.mass) = _
      ring
  refine {
    h.toWideEnough with
    anti := fun hw => (kernels hw).anti
    dist_le := fun hw f g => by rw [dist_eq_rdist]; exact (kernels hw).rdist_le f g
    zero := fun hw => (kernels hw).zero
    rank := fun hf => ?_
    slotK_bot := fun B w => (h.label.slot_laws h.tape B w).profile
    visible := ?_
    rational := ?_
    rad := ?_
    res := ?_
  }
  · rw [← rk' hf, Sb.rk_top]
    exact (sub_sub_cancel ..).symm
  · rintro (_|B) w f hw
    · exact h.good.visible hw f
    let g := f ⊓ B.profile
    obtain ⟨u, huu, hu⟩ := h.dense (P₀ := .slot B) (f := g)
      (show 0 < g.mass+1 by linarith [g.mass_nonneg])
      (by linarith) inf_le_right
    have k := h.label.slot_laws h.tape B w
    change (t.S B w).Visible (l.slotK B w f)
    rw [← k.clip]
    exact mem_closure_of_tendsto (k.continuous.continuousAt.tendsto.comp huu)
      (Eventually.of_forall fun n => (hu n).2.regular B w)
  · rintro (_|B) w f hw hr
    · exact hr.kernel_rat h.label h.tape hw
    · exact hr B w
  · intro p w w' f q hf hq hw
    apply Mor.GapAdj.of_pull (Mor.gap_gc _)
    · cases p with
      | tape => exact h.label.kernel_rad_pull h.tape hq hf.valid hw f
      | slot B => exact h.label.slot_rad_pull h.tape hq B hw f
    · rw [rk' hf, rk' (hf.up hw)]
  · intro p p' w f hf le hf'
    apply Mor.GapAdj.of_pull (Mor.gap_gc _)
    · match p, p' with
      | .tape, .tape =>
        simp [Port.resG, Port.res, Bundle.map]
      | .tape, .slot B => exact (h.label.kernel_fit h.tape hf.valid hf').symm
      | .slot B, .slot C => exact (h.label.slot_res_fit h.tape w le hf').symm
      | .slot _, .tape => exact False.elim le
    · rw [rk' hf, rk' hf']

public theorem PacketAPI.proved : PacketAPI := ⟨fun h => packet h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
