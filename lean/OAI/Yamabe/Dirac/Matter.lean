module
public import OAI.Yamabe.Dirac.MatterAdjoint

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

/-- Spinor symbol. -/
@[expose, implicit_reducible]
def spinorCliffordPair : CliffordPair SpinGaugeGroup.rotRep Spinor Spinor where
  ρ := SpinGaugeGroup.pos
  τ := SpinGaugeGroup.neg
  σ := Spinor.cliff
  ς := Spinor.cliff'
  g := Gram.std Spinor
  h := Gram.std Spinor
  adj := matter_adj
  cliff := Spinor.cliff'_cliff
  cliff' := Spinor.cliff_cliff'

@[simp] lemma spinorCliffordPair_ρ : spinorCliffordPair.ρ = SpinGaugeGroup.pos := rfl
@[simp] lemma spinorCliffordPair_τ : spinorCliffordPair.τ = SpinGaugeGroup.neg := rfl
@[simp] lemma spinorCliffordPair_σ : spinorCliffordPair.σ = Spinor.cliff := rfl
@[simp] lemma spinorCliffordPair_ς : spinorCliffordPair.ς = Spinor.cliff' := rfl
@[simp] lemma spinorCliffordPair_g : spinorCliffordPair.g = Gram.std Spinor := rfl
@[simp] lemma spinorCliffordPair_h : spinorCliffordPair.h = Gram.std Spinor := rfl

end Yamabe.Dirac

end

end

end OAI
