module

public import OAI.NumberTheory.Langlands.ThroughTransverse
public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.Transverse.Echo
import OAI.NumberTheory.Langlands.Transverse.Echo.StairConclusion
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.Transverse.Echo.EchoOp
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.WireOp

/-! Transfer strong transversal to expanded wires. -/

public section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac
open Transverse

lemma strong_tf {A B : Ac.{0}} [Tensor A] [Tensor B] {r : A → ℝ} {s : B → ℝ}
    (t : Strong r) (F : TFun A B) (sur : Function.Surjective F.obj) (eqn : ∀ X, s (F X) = r X) :
    Strong s where
  all_sizes v hv := by
    obtain ⟨X,rfl⟩ := t.all_sizes v hv
    exact ⟨_,eqn X⟩
  project X Y := by
    obtain ⟨X,rfl⟩ := sur X
    obtain ⟨Y,rfl⟩ := sur Y
    obtain ⟨W,f,u,p⟩ := t.project X Y
    rw [eqn Y]
    exact ⟨F W,_, (eqn W).trans u, p.tf F eqn (F.mul Y W).symm⟩

variable {N C : Ac.{0}} [Tensor N]
    [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

theorem strong_both [QLinear N] [ApproxAPI]
    (F : TFun N (FB C)) (e : Echo (rank F))
    (sz : ∀ t : ℝ, 0 ≤ t → ∃ X, rank F X = t) :
    Strong (rank F) ∧ Strong (fun X : N.op => rank F X.unop) := by
  let p := port F one_pos
  have h (X) : rank F X = p.sys.mass X := ((p.mass_eq X).trans (port_rank ..)).symm
  refine ⟨e.strong ?_ sz, e.op.strong ?_ sz⟩
  · rw [funext h]
    exact p.sys.weighting
  · have hm : (fun X : N.op => rank F X.unop) = p.sys.op.mass :=
      funext fun X => (h X.unop).trans (p.sys.mass_op X.unop).symm
    rw [hm]
    exact p.sys.op.weighting

end OAI.NumberTheory.Langlands.Low
