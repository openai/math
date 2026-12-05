module
public import OAI.Yamabe.Dirac.Symbol
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.CliffordSymbol
import OAI.Yamabe.Monopole.GaugeActions
import OAI.Yamabe.Manifolds.Gram.Basic

namespace OAI

/-!
# The matter Clifford representation
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Monopole

theorem matter_adj : AdjointSymbols SpinGaugeGroup.rotRep SpinGaugeGroup.pos SpinGaugeGroup.neg
    Spinor.cliff Spinor.cliff' (Gram.std Spinor) (Gram.std Spinor) := by
  have ho (k) (e f : E4) : ⟪SpinGaugeGroup.rotRep k e, SpinGaugeGroup.rotRep k f⟫ = ⟪e, f⟫ :=
    (SO4.val (SpinGaugeGroup.rot k)).inner_map_map _ _
  exact ⟨⟨ho, SpinGaugeGroup.cliff_pos⟩, ⟨ho, SpinGaugeGroup.cliff'_neg⟩, .std _, .std _,
    SpinGaugeGroup.inner_pos, SpinGaugeGroup.inner_neg, Spinor.inner_cliff⟩

end Yamabe.Dirac

end
end
end OAI
