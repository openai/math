module

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-- Gauge factors: A,B,C are the three simple factors (`some`), D the abelian one (`none`). -/
abbrev Node := Option (Fin 3)

/-- Orthonormal real basis labels. Each simple factor has axes Z,X,Y. -/
abbrev Axis := (Fin 3 × Fin 3) ⊕ Unit

def Axis.node : Axis → Node
  | .inl p => some p.1
  | .inr _ => none

@[simp] theorem Axis.node_inl (p : Fin 3 × Fin 3) : Axis.node (.inl p) = some p.1 := rfl

@[simp] theorem Axis.node_inr (u : Unit) : Axis.node (.inr u) = none := rfl

end Yamabe.Monopole

end

end

end OAI
