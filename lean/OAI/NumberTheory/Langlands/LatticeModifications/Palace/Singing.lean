module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore

/-!
# Encore at the deployed palace: a named audience
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palace

open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable (W : Palace S) [W.Excellent] (p : Nat.Primes)

/-- Take sky samples from the actual outposts of the Palace.
Thus at every seat of this Encore the voice is the deployed one,
with the landing provenance of `W.root`. -/
abbrev encore : letI := W.center p; Encore (W.B.prime p) :=
  letI := W.center p
  {
    seat e := {
      C := (W.venue p e).R.C
      s := (W.root p e).s
      actual := (W.root p e).actual
    }
    agrees e := (W.root p e).site
  }

theorem encore_vox (e) :
    letI := W.center p
    (W.f.soloist ((W.encore p).seat e).s).vox = (W.o p e).vox := by
  let := W.center p
  exact congrArg (fun a => Vocalist.vox a) (W.root p e).sings

theorem encore_voice (e) :
    letI := W.center p
    ((W.encore p).perform W.f e).D = (W.o p e).vox :=
  letI := W.center p
  W.encore_vox ..

theorem perform_encore :
    letI := W.center p
    (W.encore p).perform W.f = Stack.roster W.toAtrium p := by
  let := W.center p
  funext e
  let s := Stack.roster W.toAtrium p e
  have same (v) (h : (W.fleet p).has v) (eq : v = s.D) :
      {s with D := v, has := h} = s := by
    subst v
    rfl
  let t := (W.encore p).perform W.f e
  exact same t.D t.has (W.encore_voice p e)

end OAI.NumberTheory.Langlands.LatticeModifications.Palace
