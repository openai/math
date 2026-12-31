module

public import OAI.NumberTheory.Langlands.ShadowLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Graph denominators

Definition `fc:binary:denominator`. We formulate the primal
construction. A mill gives the Lie tape data, width and amplification.
There are then two profiles on that mill; we identify one's kernel
(subbundle) and the other's quotient with wires; translate; and compose.

Here "identify a kernel" by definition means give a strict arrow
into the total wire, of generic range that kernel, with full generic
and tangent rank; likewise "identify a quotient". Thus we require
strict reversibility with respect to the kernel/quotient (in the
rank formulation). In particular the notion allows strict
identifications given by splittings, available in the gate construction.

Conventions:
* At any stage `L : T.Level`. Lie levels are those of our tower of
  straight representatives. Any `IsTape` on one such level ≤ L,
  any bandwidth. Identifications at stage L.
* We in fact allow the two mill profiles to be arbitrary Borel
  profiles, even zero. And the amplifier can have rank zero.
  We still use *smooth cylindrical* outer profile. This and the
  convention on Lie tapes specify which denominators to include for
  selection; extra denominators force more closure rules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Level
open scoped Ac

variable {B : Base} {T : Tower B}

/-- Mill for graph gates, on a Lie tape at nonnegative width. -/
structure Mill (q : LieQuotient T.K) where
  r : ℝ
  t : Tape B.P r
  l : t.Label q.G
  works : (lie q).IsTape l
  w : ℝ
  hw : 0 ≤ w
  neutral : (t.T w).Neutral
  V : B.R.NG

variable [B.R.NeutralTensor] [SecondCountableTopology T.K]

namespace Mill

variable {q : LieQuotient T.K} (m : Mill q)

def mult : ℝ := m.t.mult * (B.R.ofNG m.V).rank

/-- Bare tape wire. -/
abbrev bare : B.R.NG := m.neutral.inNG

/-- Total wire with amplifier. -/
abbrev wire : B.R.NG := m.bare ⊗ₒ m.V

/-- Amplified kernel cut. -/
abbrev kernel (A : Profile q.G) : (B.R.ofNG m.wire).Cut :=
  (m.l.kernel m.w A).tensor ⊤

variable (L : T.Level) {X Y : B.R.NG}

structure Into (B' : Profile q.G) (i : Mor X m.wire) : Prop where
  fits : B'.mass ≤ m.w
  firm : L.wires.FirmIn i
  image : (B.R.ng.map i).range = m.kernel B'

structure Onto (A : Profile q.G) (p : Mor m.wire Y) : Prop where
  fits : A.mass ≤ m.w
  firm : L.wires.FirmOut p
  ker : (B.R.ng.map p).ker = m.kernel A

/-- Kernel and quotient identifications for A (first leg) and B (second leg).
We do not require width equal to sum of masses here: this is useful
at intermediate widths too. -/
structure Provides (A B' : Profile q.G) (i : Mor X m.wire) (p : Mor m.wire Y) : Prop where
  below : lie q ≤ L
  into : m.Into L B' i
  onto : m.Onto L A p

end Mill

namespace Level

variable (L : T.Level) {X Y P : B.R.NG}

/-- Comparison operator (through a mill's total wire or otherwise). -/
abbrev compareOp (i : Mor X P) (p : Mor P Y) (x y : L.Z) : Mor X Y :=
  L.wires.score.tr y i ≫ₐ L.wires.score.tr x p

/-- Lie tape shape, with second leg inclusion followed by
first leg quotient. -/
def MillShape (d : L.Z → L.Z → Mor X Y) : Prop :=
  ∃ q : LieQuotient T.K, ∃ (m : Mill q) (A B' : Profile q.G), m.w = A.mass + B'.mass ∧
    ∃ (i : Mor X m.wire) (p : Mor m.wire Y),
      m.Provides L A B' i p ∧ d = L.compareOp i p

structure IsDenominator (U : Pattern L.Z) (d : L.Z → L.Z → Mor X Y) : Prop where
  profile : U.IsProfile
  shape : L.MillShape d ∨ L.MillShape (fun x y => d y x)
  shield : L.wires.Shield U d

/-- Permitted denominators. -/
@[implicit_reducible] def denoms : L.wires.Denoms where
  Has := L.IsDenominator

theorem isDenominator {U} {d : L.Z → L.Z → Mor X Y}
    (h : L.denoms.Has U d) : L.IsDenominator U d := h

end Level

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
