module

public import OAI.Yamabe.AntiSelfDual.DiracBlock
public import OAI.Yamabe.Index.SymbolData

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Index
open Manifolds Monopole

/-- Real scalar adjoint augmented anti-self-dual symbol. -/
@[implicit_reducible] def scalarSymbol : SymbolData (AntiSelfDual.Target ℝ) (AntiSelfDual.Source ℝ) :=
  (AntiSelfDual.block SpinGaugeGroup.rot 1 (Gram.std ℝ)
    ⟨fun x y => real_inner_comm y x, fun {_} => real_inner_self_pos.mpr⟩
    (fun _ _ _ => rfl)).flip

end Yamabe.Index

end

end OAI
