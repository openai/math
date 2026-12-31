module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Airport
public import OAI.NumberTheory.Langlands.Low.Dock.KnobLabel

/-!
# Retaining battery provenance

Expose the Airport landing that produced the deployed knob.
Working *on* the fixed podium avoids heterogeneous transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Warehouse
variable (W : Warehouse S)

/-- Re-form the landing when given label data on a deployed podium.
`id.seq` follows the landing conventions. -/
abbrev returnFlight (a : Place.Podium W.bg)
    (D : Low.Dock a.A a.R.F)
    (label : D.Label ((TFun.id _).seq a.emb) W.M0) :
    Low.Landing a.R.C W.M0 (TFun.id W.B.R.N) where
  B := a.A
  F := a.R.F
  dock := D
  enter := a.emb
  label := label

/-- Sample, landing licenses, and match with the deployed knob via
the relabeling along `TFun.id_seq`. Transport stated by elimination
for predicates on labels, so in particular any installations
witnessed on one label may be carried to the other. -/
structure Origin (p : Nat.Primes) [(W.B.prime p).Central] (e : (W.B.prime p).Eval) (a : Place.Podium W.bg)
    (v : Vocal (W.f.rep.seq a.cast.core) (W.fiber p e))
    (k : a.R.door.Knob a.emb W.M0) where
  s : SkySample (W.B.prime p) a.R.C
  D : Low.Dock a.A a.R.F
  fit : D.Fits a.R.door
  l : D.Label a.emb W.M0
  l' : D.Label ((TFun.id _).seq a.emb) W.M0
  actual : s.Actual
  site : s.e = e
  sings : W.f.soloist s = W.vocalist p e (V := a.cast) v
  knob : l.knob fit = k
  landed : Landed W.B p s (W.returnFlight a D l')
  relabel (P : ∀ G, D.Label G W.M0 → Prop) : P _ l' → P _ l

end Warehouse

namespace Palace
variable (W : Palace S)

abbrev origin (p e) :=
  letI := W.center p
  W.Origin p e (W.venue p e) (W.vocal p e) (W.knobAll p e)

def Homeward : Prop := ∀ p e, Nonempty (W.origin p e)

end Palace
end OAI.NumberTheory.Langlands.LatticeModifications
