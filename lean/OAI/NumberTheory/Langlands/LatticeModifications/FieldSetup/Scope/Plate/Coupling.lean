module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Take
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene

/-! # Coupling a pair of meter scans -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Real MeterTree

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool}

/-- Normal comparison on the band, coupling with two modified desk states.
`cost` is the raw, unturned price of the comparison. The frames have the
`false` striker variant on the first lane and `true` striker on the second.
Output readings use X for **both** lanes. Precision demands are temperatures
`low` on output and `high` on input. -/
def Coupling (X Y : l.Plate a s) (t : S.clock.Color)
    (b : Option S.clock.Aux) (i : Fin (a.pairs s b))
    (v w : S.Bank b (FrameC p)) (cost low high : ℝ) : Prop :=
  let h := a.bandSplit s b i t
  let d := striker t (a.panel s b i)
  ∀ j u m, (h.split (a.slab p s t) j).Hit p m u →
    let r := u + m * Digit.logP p
    Link (high * exp (-u)) (low * exp (-u))
      ((p.val : ℚ)^S.extraExp)
      ((X.traj (d false) b).M u) ((Y.traj (d true) b).M u)
      (X.take (d false) r m (h.lift X.frame v j))
      (X.take (d true) r m (h.lift X.frame w j))
      (h.lift 0 1 j) ((p.val : ℝ)^m * h.lift 0 cost j)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
