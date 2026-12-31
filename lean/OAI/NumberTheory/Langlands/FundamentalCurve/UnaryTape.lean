module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WindowUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic

/-!
# Tape and jets on unary wires

All tape wires indexed by nonnegative width. The definitions
below use `takeCut` (a priori with dummy output); the law
`OnWires` says all requested cuts are really in the system, and
the sections are constants.
At full level on an atlas tape `A`, `A.isTape.wire w` is definitionally
`A.wire w.property`, and likewise for radices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
variable {X : B.R.N}

/-- Wire of a width. -/
@[instance_reducible] def wire (w : NNReal) : B.R.N :=
  (hl.tape.neutral w.property).inN

/-- Radix arrow (consult when p used and w ≤ u). -/
@[instance_reducible] def rad (p : Nat.Primes) (w u : NNReal) :
    Mor (hl.wire w) (hl.wire u) :=
  t.radT p w u

/-- Slot kernel. -/
def kernel (w : NNReal) (f : Profile L.K) : L.unary.pred (hl.wire w) :=
  L.takeCut (l.kernel w f)

/-- Jet. -/
def jet (w : NNReal) (f : Profile L.K) (x : L.unary.pred X) :
    L.unary.pred (X ⊗ₒ hl.wire w) :=
  L.takeCut (Jet.jet l L.sample .tape w f (B.R.ofN X) (L.D.sub.incl x))

/-- Tape sections. -/
def sections (w : NNReal) (x : L.unary.pred X) : L.unary.pred (X ⊗ₒ hl.wire w) :=
  L.takeCut ((Jet.jetSource l).sections L.sample w (B.R.ofN X) (L.D.sub.incl x))

/-- Compatibility with ambient cuts. -/
structure OnWires : Prop where
  incl_kernel (w) (f) :
    L.D.sub.incl (hl.kernel w f) = l.kernel w f
  incl_jet {w : NNReal} {f : Profile L.K} (hf : f.mass ≤ w) {X} (x : L.unary.pred X) :
    L.D.sub.incl (hl.jet w f x) =
      Jet.jet l L.sample .tape w f (B.R.ofN X) (L.D.sub.incl x)
  incl_sections (w : NNReal) {X} (x : L.unary.pred X) :
    L.D.sub.incl (hl.sections w x) =
      (Jet.jetSource l).sections L.sample w (B.R.ofN X) (L.D.sub.incl x)
  sections_const (w : NNReal) {X} (x : L.unary.pred X) :
    L.constants.mem (hl.sections w x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Tower

class HaveUnaryTape : Prop where
  onWires {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l) :
    hl.OnWires

namespace Tower.Level.IsTape
export HaveUnaryTape (onWires)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
