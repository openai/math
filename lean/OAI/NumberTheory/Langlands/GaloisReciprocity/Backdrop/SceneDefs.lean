module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec

/-!
# Backdrops

Arithmetic specialization of a Sky (one Lie level, with chosen good primes
and motions). Provides a concrete Seat on each simultaneous tape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections FundamentalCurve

variable {B : Base}

/-- Data of a sky from the motion tower. -/
structure Backdrop (T : Tower B) where
  q : LieQuotient T.K
  good : Nat.Primes → Prop
  frob : Nat.Primes → q.G
  m : PrimeMotion B.P q.G

namespace Backdrop

variable {T : Tower B} (c : Backdrop T)

/-- For energy we use the original motion at this level. -/
@[instance_reducible] def sky : Sky where
  G := c.q.G
  good := c.good
  frob := c.frob
  energy f := modeEnergy (T.motion c.q).retainedᶜ (T.motion c.q).law f.signal

/-- For seating we use the backdrop motion (allowing more primes retained). -/
@[instance_reducible] def seat (A : T.Atlas) : Seat B.R c.sky where
  P := B.P
  L := 1/50
  t := A.tape
  l := A.label.post c.q.proj
  m := c.m

end Backdrop
end OAI.NumberTheory.Langlands.GaloisReciprocity
