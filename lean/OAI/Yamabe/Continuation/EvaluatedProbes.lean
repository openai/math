module
public import OAI.Yamabe.Continuation.ProbeRecursion
public import OAI.Yamabe.Continuation.Resolvent
public import OAI.Yamabe.Monopole.Operator

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.ResolventProbe
open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X] [Model X (Rn 4)]
variable {P : Bundle X SO4}

/-- The bundle of auxiliary fields. -/
abbrev uBundle (B : Bundle X SpinGaugeGroup) : VectorBundle X AuxiliaryFiber :=
  B.push uRep

/-- Connection on the auxiliary bundle. -/
abbrev uConn (q : Equation X) (c : Configuration X) : VectorConnection X AuxiliaryFiber :=
  Connection.push uRep (q.conn c.A)

def input (q : Equation X) (B : Bundle X SpinGaugeGroup) (c : Configuration X) (x : X) : InputFiber :=
  (q.Fplus B c.A x, c.v x)

/-- Evaluate a probe field. This makes sense by raw functions, but intends
a valid configuration for a good bundle over `P`. -/
def IteratedProbe.eval : IteratedProbe P → Equation X → Bundle X SpinGaugeGroup → Configuration X → X → AuxiliaryFiber
  | .start ε f => fun q B c =>
    resolvent (uBundle B) q.metric (uConn q c) ε (fun x => f.f x (input q B c x))
  | .more ε a s => fun q B c =>
    resolvent (uBundle B) q.metric (uConn q c) ε (fun x => a.val x • IteratedProbe.eval s q B c x)

theorem IteratedProbe.eval_eq (s : IteratedProbe P) (q : Equation X)
    (B : Bundle X SpinGaugeGroup) (c : Configuration X) :
    s.eval q B c =
      resolvent (uBundle B) q.metric (uConn q c) s.scale
        (fun x => s.rhs x (input q B c x, s.tail.eval q B c x)) := by
  cases s <;> rw [IteratedProbe.eval] <;> rfl

/-- Evaluate a perturbation in the monopole equation target. -/
def Source.eval (σ : Source P) (q : Equation X) (B : Bundle X SpinGaugeGroup) (c : Configuration X) :
    Output X :=
  fun x => σ.finish.f x
    (c.v x, ProbeTuple.mk (fun s : σ.seeds => s.val.eval q B c x))

end Yamabe.Continuation.ResolventProbe

end

end

end OAI
