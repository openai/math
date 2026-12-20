module

public import OAI.NumberTheory.RankCircuits.Leaf.Channel
public import OAI.NumberTheory.RankCircuits.NSA.Real

/-!
Hyper counterparts of Leaf channels. Basic definitions only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf

open NSA

@[internal] def HProb (P : Obj) : Obj := ★(Prob P)
@[internal] def HChannel (P : Obj.{0}) : Obj := ★(Channel P)

namespace HChannel

variable {P Q : Obj.{0}}

@[internal] def out (K : HChannel P) : Obj := ★(K.Out)

instance (K : HChannel P) : HFinite (out K) := by standardize; infer_instance

@[internal] def k (K : HChannel P) (p : P) : HProb (out K) := ★(K.k p)

@[internal] def delta [f : HFinite Q] (x : P ⟶ᵢ Q) : HChannel P :=
  ★(letI := f; Channel.delta x)

@[internal] def pull (K : HChannel P) (f : Q ⟶ᵢ P) : HChannel Q := ★(K.pull f)

@[internal] def prod (K L : HChannel P) : HChannel P := ★(K.prod L)

end HChannel

end OAI.NumberTheory.RankCircuits.Leaf
