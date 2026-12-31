module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duct
public import OAI.NumberTheory.Langlands.LatticeModifications.Spire.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePath
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne

/-!
# Head of the approval tree

We choose one approved crown for the stationary geometry of *both*
slots. It is their common unary pricing stage, compatible as well
with joint geometry as aperture masks vary (provided clearance of
the sovereign threshold).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

structure Head (P : Site l y) where
  neutral : P.s.Neutral
  D : Diadem (P.s.rise neutral)
  k : Crown D

namespace Head

variable {P : Site l y} (H : Head P)

abbrev rise := P.s.rise H.neutral
abbrev stamps := P.s.stamps H.neutral

structure Good (c : Census) : Prop where
  funded : H.D.stamp.Funded
  fits : H.D.Fits H.stamps
  accepted : c.accept H.k

structure Enough (c : Census) (m : Threshold) : Prop extends H.Good c where
  high : H.D.High m

abbrev table := H.k.table H.stamps

end Head

/-- Provincials at approved crowns with no further threshold. -/
def Allows (c : Census) (P : Site l y) (R : Province l) : Prop :=
  ∃ H : Head P, H.Good c ∧ R = H.k.province


namespace Head

variable {P : Site l y} (H : Head P)

/-- The unary pricing stage over the head's province. -/
abbrev stage (d : Bool) :=
  H.table.plain (P.side d) (P.t.sched.paint (P.side d))

abbrev counter (d : Bool) (X : H.D.Rig) :=
  (H.stage d).book.q X

abbrev price (d : Bool) (X : H.D.Rig) :=
  (H.stage d).price X

/-- The head is lit at both unary slots. -/
def Lit (R : Legend.Patch l) : Prop :=
  ∀ d, (H.stage d).Active R P.t (P.s.slot d)

lemma ok (d : Bool) (X : H.D.Rig) : (H.stage d).book.ok X := trivial

end Head
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
