module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
public import OAI.NumberTheory.Langlands.AG.Stack

/-! # Weak K through roofs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [WK.StackAPI k]
variable {X Y Z : Node k}

namespace Roof

variable (r : Roof X Y)

def kEquiv : X.K ≃ₗ[ℚ] r.domain.K :=
  LinearEquiv.ofBijective r.forget.kPull
    (WK.StackAPI.restrict X.gd r.surj.fpqc rfl)

def kPull : Y.K →ₗ[ℚ] X.K :=
  r.kEquiv.symm.toLinearMap.comp r.leg.kPull

lemma kPull_spec (y) : r.forget.kPull (r.kPull y) = r.leg.kPull y :=
  r.kEquiv.apply_symm_apply _

lemma Over.kPull {r : Roof X Y} {v : Map Z X} {w : Map Z Y} (h : r.Over v w) (y) :
    v.kPull (r.kPull y) = w.kPull y := by
  obtain ⟨a,hv,hw⟩ := h
  rw [← hv.kPull_eq,← hw.kPull_eq,Map.kPull_trans,r.kPull_spec,Map.kPull_trans]

end Roof

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
  [BMLaws (Space k)] [CycleAPI k] [ChargeAPI k]

lemma Map.pull_charge (u : Map X Y) (y) :
    u.pull (EO.charge y) = EO.charge (u.kPull y) :=
  EO.pullLE_charge Y.support X.support u.map u.sub y

lemma Roof.pull_charge [EAPI k] (r : Roof X Y) (y) :
    r.pull (EO.charge y) = EO.charge (r.kPull y) := by
  apply r.pull_ext
  rw [r.pull_spec,Map.pull_charge,Map.pull_charge,r.kPull_spec]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
