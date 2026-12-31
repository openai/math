module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToothRack.Tooth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Forte.ForteRing

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

theorem tooth_steps {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
    (L : T.Level) [L.CompactLaws] [L.EnvelopeSupply]
    [HaveCompact] [B.R.Spot] [B.R.TotalOnKit] [B.R.SlopeKit] [B.R.Coherent]
    [B.R.TraceReading] : L.ToothRack where
  ready {s p} hp {D} hg {ε} he := by
    obtain ⟨t, ht, h⟩ := hp.lower
    obtain ⟨d, hd, dt, de⟩ : ∃ d : ℝ, 0 < d ∧ d < t ∧ d < ε := by
      obtain ⟨d, p, m⟩ := exists_between (lt_min ht he)
      exact ⟨_,p, lt_min_iff.mp m⟩
    obtain ⟨lo, rl, el⟩ := hp.interval h (a := -d) (b := -(d/2)) (by linarith) (by linarith)
    obtain ⟨hi, rh, eh⟩ := hp.interval h (a := d/2) (b := d) (by linarith) (by linarith)
    obtain ⟨u,ha,hb,ea⟩ := hp.streak
    have nn (x) (hx : x ∈ (L.venue s : Set L.CompactPt)) : 0 ≤ p x := hp.nonneg x
    refine ⟨u, lo, hi, ha, hb, ?_, ?_⟩
    · intro v hl hh
      have ev := el.of_compare eh (L.guardDepth_nonneg nn hd.le) rl rh hl hh
      have ev' := ev.mono (L.guardDepth_mono _ _ (neg_le_neg de.le))
        (L.guardDepth_mono _ _ de.le)
      rw [hp.guardDepth_eq, hp.guardDepth_eq] at ev'
      rw [sub_eq_add_neg, ← neg_smul]
      exact ev'
    · have inv (z : L.Z) : Set.MapsTo (fun x : L.CompactPt => (z • x : L.CompactPt)) (L.venue s) (L.venue s) := by
        intro x hx
        change (z • x).label ∈ s
        rw [CompactPt.label_smul]
        exact hx
      obtain ⟨U,hU,δ,hδ,g⟩ := hg (L.venue s).isCompact inv (h := p)
        p.continuous.continuousOn nn (half_pos hd)
      refine ⟨U,hU,δ,hδ,?_⟩
      filter_upwards [ea δ hδ] with i ih σ hσ thin W
      have f := g σ hσ thin _ (ih.withRight nn hδ.le W)
      exact ⟨el.compare f le_rfl, Envelope.compare f eh le_rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
