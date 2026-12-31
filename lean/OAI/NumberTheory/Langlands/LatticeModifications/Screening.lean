module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Jitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
public import OAI.NumberTheory.Langlands.DG.Score

/-!
# Screening: actor's bill

This is the low-level signature for producing a spectator action.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG

namespace Bench.Setting.Tinsel

variable {I : Type} {U : UFrame I} {B : I → Bench} {s : Setting U B}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]

/-- A price action on the metal. -/
structure Amplifies (c : s.Tinsel A) (Y : Mint (Heart.step U s.H))
    (p : Performance Y.metal.C A) : Prop where
  rise : Nonempty (c.action.ModData p.action Y.rise)
  H0 : Nonempty (p.action.ModData c.action Y.H0)
  factor (a) : Y.metal.price.Factor Y.metal.price (fun x => p.action x a) (c.rank a)

end Bench.Setting.Tinsel

namespace PIT.Folio.Prompt
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  (q : F.Prompt L m A)

abbrev House := F.studio.test.Rep q.Y.metal.C

variable (e : Performance (F.venue L m).C A)

/-- Basic output on the venue. -/
structure Lights : Prop where
  revel : (F.venue L m).Revel q.c.rank e
  plays : ∃ b : q.Cue e.action, b.Plays ∧ b.Jitter


/-- Venue action compatible up to shadow with a concert on
tester representations. Used for pulling probe directions. -/
def Sends (t : Concert q.House A) : Prop :=
  Nonempty (e.data.Bridge t.data (acFunctor q.gauge.look.h))

abbrev Displays (p : Performance q.Y.metal.C A) : Prop :=
  ∀ a, Nonempty (e.action.ModData p.action (acFunctor (q.gauge.atEye a)))

/-- Given a performance on the metal, the whole promised output. -/
def Screening (p : Performance q.Y.metal.C A) : Prop :=
  ∀ t : Concert q.House A, p.concert.Posts t →
    ∃ e, q.Lights e ∧ q.Sends e t ∧ q.Displays e p

end PIT.Folio.Prompt
end OAI.NumberTheory.Langlands.LatticeModifications

