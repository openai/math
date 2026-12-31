module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Coefficient moves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- A shifted cylinder between bundles. -/
structure Pad (A B : R.Bundle) where
  Z : R.N
  e : IsoA ((R.ofN Z).obj ⊗ₒ A.obj) B.obj

namespace Pad

variable {A B : R.Bundle} (p : Pad A B)

abbrev carrier := (R.ofN p.Z)

def rank : ℝ := p.carrier.rank

def pad (X : A.Cut) : B.Cut :=
  ((p.carrier.tensor A).map B p.e.hom).push ((tLeft p.carrier.gen).sub X)

def extend (C : R.Bundle) : Pad (A.tensor C) (B.tensor C) where
  Z := p.Z
  e := (tAssoc _ _ _).symm.trans ((tRight C.obj).iso p.e)

variable [R.NeutralTensor]

def left (Z X : R.N) : Pad (R.ofN X) (R.ofN (Z ⊗ₒ X)) :=
  ⟨Z, IsoA.refl _⟩

def right (X Z : R.N) : Pad (R.ofN X) (R.ofN (X ⊗ₒ Z)) :=
  ⟨Z, tBraid _ _⟩

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
