module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength

/-!
## Replica inequality, API

A trial result at diagonal windows is close to a scalar
if its two copies on independent wires are close to each other.
The inequality compares directed gaps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace WinRead

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

def ScalarGap (p : WinRead S) (d : ℝ) {X} (x : p.pred X) : Prop :=
  gap x (p.mark (d - rk x / S.mass X) X) * S.mass X ≤
    gap (p.ten.cyl X x) (p.ten.lcyl X x)

def Replica (p : WinRead S) (d : ℝ) : Prop :=
  ∀ {V : C → Type} {I : Type} {X} (t : PPTrial V I X) (y : ∀ {Z}, V Z → S.pred Z) (a : I → ℝ),
    p.ScalarGap d (p.trial t y a)

end WinRead

class HaveReplica : Prop where
  replica {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] {y i : J} (hi : i ≠ y)
    (z) {d : ℝ} (hd : 0 ≤ d) :
    (T.diagRead y i z d).Replica d

namespace Tower
export HaveReplica (replica)
end Tower

end OAI.NumberTheory.Langlands.FundamentalCurve
