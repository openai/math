module

public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Manifolds.Alternating.Basic

namespace OAI

/-! Pointwise form estimates in soldered norms. -/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}
  {U W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {q : ℕ}

namespace Solder

variable (θ : Solder X (Rn d))

lemma unsolder_contract (v : X → TangentFiber X) (ω : Form X V (p+1)) {x : X}
    (hx : (θ x).IsInvertible) :
    θ.unsolder (fun y => Alternating.contract (v y) (ω y)) x =
      Alternating.contract (θ x (v x)) (θ.unsolder ω x) := by
  simp only [unsolder, Alternating.contract_pull, hx.inverse_apply_self]

lemma altNorm_contract_le (v : X → TangentFiber X) (ω : Form X V (p+1)) {x : X}
    (hx : (θ x).IsInvertible) :
    θ.altNorm (fun y => Alternating.contract (v y) (ω y)) x ≤ θ.altNorm ω x * ‖θ x (v x)‖ := by
  rw [altNorm, θ.unsolder_contract _ _ hx]
  exact Alternating.norm_contract_le _ _

lemma unsolder_wedge (B : X → U →L[ℝ] V →L[ℝ] W)
    (α : Form X U p) (β : Form X V q) (x : X) :
    θ.unsolder (fun y => Alternating.wedge (B y) (α y) (β y)) x =
      Alternating.wedge (B x) (θ.unsolder α x) (θ.unsolder β x) :=
  Alternating.pull_wedge _ _ _ _

lemma altNorm_wedge_le (B : X → U →L[ℝ] V →L[ℝ] W)
    (α : Form X U p) (β : Form X V q) (x : X) :
    θ.altNorm (fun y => Alternating.wedge (B y) (α y) (β y)) x ≤
      2 ^ (p+q) * ‖B x‖ * θ.altNorm α x * θ.altNorm β x := by
  rw [altNorm, θ.unsolder_wedge B α β x]
  exact Alternating.norm_wedge_le _ _ _

lemma unsolder_scalarWedge (α : Form X ℝ p) (β : Form X V q) (x : X) :
    θ.unsolder (fun y => Alternating.scalarWedge (α y) (β y)) x =
      Alternating.scalarWedge (θ.unsolder α x) (θ.unsolder β x) :=
  θ.unsolder_wedge (fun _ => ContinuousLinearMap.lsmul ℝ ℝ) α β x

lemma altNorm_scalarWedge_le (α : Form X ℝ p) (β : Form X V q) (x : X) :
    θ.altNorm (fun y => Alternating.scalarWedge (α y) (β y)) x ≤
      2 ^ (p+q) * θ.altNorm α x * θ.altNorm β x := by
  rw [altNorm, θ.unsolder_scalarWedge α β x]
  exact Alternating.norm_scalarWedge_le _ _

lemma altNorm_castDegree (h : p = q) (α : Form X V p) (x : X) :
    θ.altNorm (fun y => Alternating.castDegree h (α y)) x = θ.altNorm α x := by
  subst h
  rfl

end Solder
end Yamabe.Manifolds

end

end

end OAI
