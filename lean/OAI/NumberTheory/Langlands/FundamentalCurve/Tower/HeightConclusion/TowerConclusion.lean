module

public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion

/-!
# Height space: pairing, levels, representation, density

First part of the height space theorem (`fc:main:harmonic`).
At a Lie quotient q the height and representation are by definition
those of the stage (`.lie q`, horizontal category completed).
`hvec` gives the vectors. `facts`: the pairing, action, density etc.
`refinement`: inclusions on vectors are by applying inclusions of
categories.
Full height is the closed sum; `CoherentHeight` gives monotonicity,
intertwining of representations, dense union of Lie levels.
`unary`: density already by individual vectors from one-variable
families at Lie levels.

Right action is by inverse, `(L.heightRep).ρ z⁻¹`. Unitarity built in.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith ED HeightFacts Level

variable [Division] {B : Base} [B.R.NeutralTensor]

structure HeightConclusion (T : Tower B) : Prop extends T.CoherentHeight where
  facts (q : LieQuotient T.K) :
    Holds (lie q).D B.heightScalar true
  inclusion {L M : T.Level} (h : L ≤ M) :
    ∃ i : BasedMap (L.horiz true).F (M.horiz true).F,
      L.D.sub.IsInclusion M.D.sub i
  refinement (L M : T.Level) (i : BasedMap (L.horiz true).F (M.horiz true).F)
      (hi : L.D.sub.IsInclusion M.D.sub i)
      {d : Type} [Fintype d] {A : Diagram d (L.horiz true).R.B} :
    Family (L.D.sub.scalar B.heightScalar true) A →
    Family (M.D.sub.scalar B.heightScalar true) (A.post i.bundleAF) ∧
      ∀ x, (L.D.sub.hvec B.heightScalar true A x).val =
        (M.D.sub.hvec B.heightScalar true (A.post i.bundleAF) x).val
  unary : Dense {v : T.height |
    ∃ (q : LieQuotient T.K) (A : Diagram Unit ((lie q).horiz true).R.B),
      Family ((lie q).D.sub.scalar B.heightScalar true) A ∧
      ((lie q).D.sub.hvec B.heightScalar true A 1).val = v.val}

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
