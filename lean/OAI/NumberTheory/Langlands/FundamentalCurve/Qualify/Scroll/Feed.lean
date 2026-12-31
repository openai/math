module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Blind

/-!
# Folding a cover leaf onto a scalar correlation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open JetLaw

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable (v : Sight B.P D)

variable (t : ℝ) (a : Sample B.P Unit) {A : B.R.N}

def feed : Leaf D A Unit → Input (B.R.ofN (A ⊗ₒ C)) Unit
  | .fixed X => .fixed (wl A C X)
  | .jet Y _ => .jet (s.corr t A Y)
  | .step g => .step g

theorem ok (read : ReadsAll B) (i : Leaf D A Unit) : (feed s t i).OK a := by
  cases i with
  | fixed => trivial
  | step => trivial
  | jet Y h => exact read.blind a (s.scalar t h)

variable (x : Multiplicative ℝ) (b : ℝ)

def xrow (k : G) (i : Leaf D A Unit) : v.γ.Cut (B.R.ofN A) b :=
  (v.probe i.ext (x,k)).window _ _

def yrow (i : Leaf D A Unit) : v.γ.Cut (B.R.ofN (A ⊗ₒ C)) b :=
  ((feed s t i).localProbe a v.γ (x,())).window _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll
