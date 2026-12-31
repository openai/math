module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageLeaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.TicketGen
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets

/-! # Proposed lifts work -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {F : Panel K (K.ord n) X.base.unop} {m : Metering K}

theorem Printed.ready [HaveOmega k] (g : Page U X F m) {l} (h : Printed U X F m l) :
    l.Ready X := by
  have := g.good
  have tk := g.rated.ticket g.reaches h.inscribed
  exact {
    patterns := tk.patterns
    reaches := g.reaches
    localLift t p := (tk.any t p).imp (fun _ hx => hx.gen.presented)
    presented ha := (tk.tally (h.stampOk ha)).gen.presented
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
