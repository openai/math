module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Privilege

/-! # Issue the photograph -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush Moray Filigree Wall AG _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Serre.Available.{0}]

variable {W : Palace S} [W.Installed]

namespace Pulp

variable {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
  {k : Crown d} {G : Face} {j : ℕ}

omit [Serre.Available] in
lemma Brief.spots {c : Census} (E : P.Brief z G j k c)
    {H : ℝ} {e : Deck frame} {m} (act : P.ActDeck G e m (fun _ => H)) :
    (P.film P.pol).Spots P.t G e m :=
  ⟨⟨_, E.viable.fits, act.under⟩, act.covers, act.ok⟩

lemma Brief.issue [BoothAPI] [Payroll W] [Bunker.EstateAPI P.l.ground]
    {c : Census} (E : P.Brief z G j k c)
    (mail : P.tape.Mailbox (W.fleet P.p) (c.emblem P.l))
    {H : ℝ} (h : 1 ≤ H) {e m} (act : P.ActDeck G e m (fun _ => H)) :
    (P.badge z G j k h e m).Issued (c.emblem P.l) :=
  (BoothAPI.serve P.slot mail).issue (E.spots act)
    ((k.worthy E.accept E.fits).active_plain (E.ordinary ()) E.slots E.fit.legal E.quake)

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
