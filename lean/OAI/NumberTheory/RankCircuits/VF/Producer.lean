/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Pool
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} {s t : Slot} {x y : ℝˢ} {p : HPrime} {o : Output z}

variable (z) in
/-- VF forecast objective in height units (lens pool metric). -/
def outlook (s : Slot) (X : (z.main.X hiSlot).Flag) (T : (z.main.X s).Flag) :=
    lowCost z s T +
      ((z.main.poolLow s hiSlot).map T).nd ((z.main.poolHigh s hiSlot).map X) ^ 2 / 2

@[legal] theorem legal_outlook (s : Slot) : Legal (outlook z s) := by unfold outlook; legal

/-- Forecast approximation, for one low slot s.
On dial and cutwise affordable. Close through mist to `Y s`,
with outlook minimizing through mist. -/
structure Forecast (X : (z.main.X hiSlot).Flag) (o : Output z)
    (s : Slot) (F : (z.main.X s).Flag) : Prop where
  onDial : F.On dial
  budget (u) :
    -(z.vf.body s 0).d (F.cut u) / z.main.G.res (wickRatio * s.nu)
      ≤ z.main.G.res (Q 4200)
  near : F.nd (o.Y s) =ₐ[z.main.G.res mist.v] 0
  optimal (T) :
    T.box amplitude →
    outlook z s X F ≤ₐ[z.main.G.res mist.v] outlook z s X T

/-- Production meets forecast for all low slots
and height upper bound on all wide sections. -/
structure Produced (X : (z.main.X hiSlot).Flag) (o : Output z) : Prop
    extends Dawn o where
  forecast {s : Slot} : Low s → ∃ F, Forecast X o s F
  height {x : ℝˢ} : Wide x →
    sectionCost z x (o.K x) ≤ₐ[z.main.G.res mist.v] highCost z X

/-- VF production theorem. Legal input family; legal outputs
meeting the guarantees wherever the input satisfies `Ready`. -/
class Producer : Prop where
  run (z : Archive) {I : NSA.Obj.{0}} [Testable I] (X : I → (z.main.X hiSlot).Flag)
    (h : Legal X) :
    ∃ o : I → Output z, Legal o ∧ ∀ i, Ready z (X i) → Produced (X i) (o i)

end OAI.NumberTheory.RankCircuits.VF
