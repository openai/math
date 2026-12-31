module

public import OAI.NumberTheory.Langlands.Low.Plus
public import OAI.NumberTheory.Langlands.Low.Road
public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.Low.StrongBridge
import OAI.NumberTheory.Langlands.Low.Plus.PlusKit
import OAI.NumberTheory.Langlands.UFrame.GermEcho

/-! Transversality on Plus, obtained from the echo on the germ. -/

public section

namespace OAI.NumberTheory.Langlands.Low.Plus

open CategoryTheory.Langlands

open scoped Ac
open Transverse

variable {K C : Ac.{0}} [Tensor K] [QLinear K]
    [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {I : Type} {U : UFrame I} [U.CI] {s : SpoolData K}
    {G : TFun (U.spool fun _ => s) (FB C)}

theorem strong [ApproxAPI] (h : Ready U s G) :
    Strong (rank (full G)) ∧ Strong (fun X : (Plus G).op => rank (full G) X.unop) := by
  let S := fun _ : I => s
  let a := U.germLift S (adapter G) (fun _ _ e => h.ae e)
  let F := a.seq (full G)
  have r : rank F = (U.germMass S).mass := funext (fun X => h.ranks X)
  have sz (t : ℝ) (ht : 0 ≤ t) : ∃ X, rank F X = t := by
    obtain ⟨X,rfl⟩ := h.sizes t ht
    use (show U.germ S from enter G X)
    rw [r]
    exact mass_enter G X
  have e : Nonempty (Echo (rank F)) := by
    rw [r]; exact U.nonempty_germEcho S
  obtain ⟨s₁,s₂⟩ := strong_both F e.some sz
  exact ⟨strong_tf s₁ a (fun X => ⟨X,rfl⟩) (fun _ => rfl),
    strong_tf s₂ a.op (fun X => ⟨X,rfl⟩) (fun _ => rfl)⟩

end OAI.NumberTheory.Langlands.Low.Plus
