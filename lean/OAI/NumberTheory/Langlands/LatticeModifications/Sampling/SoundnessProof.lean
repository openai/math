module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Soundness
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Touchdown
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Workshop.SlideTurn
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Workshop.Chords
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Accurate

/-! # Stress by chords and gate costs -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Wall AlgebraicGeometry.Langlands.CFF

theorem soundness_proof (R : Roster)
    [ChartDimAPI R.k] [UltraCharted R.k]
    [Raster R] [AccessAPI R] [ThirdAccessAPI R] [∀ S : Shape R, S.OrbitLaw] [TubeAPI]
    (frames : ∀ F : FieldOver R.toGround, Frames R.k F.K)
    [MotionAPI] [ReadingAPI] [JetLiftAPI] : Soundness R where
  sound v rings axles pulsed w correct tape := by
    rename_i F _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _
    have river := tape.feed w.world H
    have := frames F
    refine Meter.Turns.sound ?_ (VG.pi_dense F.K _) v.cuts.pos.le w.bounded
      (w.accurate v.cuts axles river)
      (w.chords v.cuts axles river)
    intro i t ht x k start
    obtain ⟨p,h,y,kick⟩ := w.kick v.cuts pulsed river ht start
    obtain ⟨c,g⟩ := w.gleam v axles h ht kick
    exact w.sweep v correct tape rings ht g

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
