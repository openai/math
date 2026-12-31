module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Sweep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileSlice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak

/-!
# Clamping a chord between two teeth

Interface used to integrate clean isogenies and displacement with the
renewal for a positive continuous profile.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level) [L.CompactLaws]

class ToothRack : Prop where
  ready {s p} (hp : L.Forte s p) {D} (hg : L.Guards D) {ε : ℝ} (he : 0 < ε) :
    ∃ (u : ℕ → L.H.Isogeny) (lo hi : L.H.Isogeny),
      Peaks atTop (fun i => (L.horiz false).realize.bundle (u i).src) (fun _ => -L.divDeg p) ∧
      Peaks atTop (fun i => (L.horiz false).realize.bundle (u i).tgt) (fun _ => 0) ∧
      (∀ v, lo.Compare v → v.Compare hi →
        L.Envelope v ((p : L.CompactPt → ℝ) - ε • (L.octave s : L.CompactPt → ℝ))
          ((p : L.CompactPt → ℝ) + ε • (L.octave s : L.CompactPt → ℝ))) ∧
      ∃ U ∈ 𝓝 (1 : L.Z), ∃ δ > 0, ∀ᶠ i in atTop,
        ∀ σ ∈ D, σ.Thin U δ → ∀ W,
          let v := σ.jet.isogeny ((u i).withRight W)
          lo.Compare v ∧ v.Compare hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

