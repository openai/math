module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Emitter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.PressureTheorem.LocalAPI
public import OAI.NumberTheory.Langlands.BlochKato.World.Stove
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.RawBasic
import OAI.ArithmeticGeometry.Langlands.Marker.Basic

/-!
# Aligning arithmetic pressure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open LinearAlgebra.Langlands.MatrixTape ArithmeticIntersections Arith Packet Mark BlochKato Section Pressure

/-- Emitter alignment for the panels from the arithmetic pressure theorem. -/
theorem planner
    [Annuli.Pricer] [Emitter] [PressureTheorem]
    [HaveMarker] [Fam.BasicAPI] [HaveSun]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
    [E.Regular] [E.R.Full] [E.R.Ambient]
    {T : PlaceTower}
    {s : Mixed.Spindle E.R} {flow : Mixed.Flow E s}
    {N : Sky finiteKit E.R} {G : GLift N}
    {M : Sky.Screen E N (Meters.Physical.script T)}
    {D : Hub} {S : Roll K}
    {W : World C n B E r ⟨s, G.regs 1⟩}
    (hs : s.Valid E.pal Set.univ 1) (hd : flow.Good T)
    (hg : G.Good) (hm : M.Valid Set.univ Meters.Physical.rate 1)
    (hj : Marking.Joint (flow.marking T ⊔ M.mark G Meters.Physical.stencil))
    (hc : C.Quality D.ℓ) (hw : W.Valid S)
    {b : W.Booth (C.surface S n)} {heat : Heat W.Ext}
    (hk : (b.kit heat).Valid) (stoked : W.Stoked G heat)
    (rate : EN.HasRate N.gen 1) (d : PosReal)
    (scale : 0 < n → d.val ^ 2 * Real.log (Nat.card (D.W n)) = 1) :
    Paid D ((b.kit heat).engine.repl d) := by
  intro hn
  refine Emitter.paid hn hc hw hs hk d ?_ hn
  intro a ha
  refine ⟨fun k m => (raw G a.mark k m).raw, ?_, ?_, ?_, ?_⟩
  · exact fun h => raw_basic G rate ha.marking.toBasic hn h
  · exact fun _ => raw_byTag G a.mark _ _
  · exact PressureTheorem.bound hs hd hg hm hj ha.good ha.marking
  · intro m _ g p t
    rw [stoked.tone, Marker.Tag.pilot_state _ _ ((ha.marking.valid g).tag n) (scale hn) rate]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity
