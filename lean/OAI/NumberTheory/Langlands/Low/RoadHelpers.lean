module

public import OAI.NumberTheory.Langlands.Low.Road
import OAI.NumberTheory.Langlands.FunctorStrict

/-! Rank and enabling a label for an identity palette. -/

public section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

variable {K C : Ac.{0}} [Tensor K]
    [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    [Wires.ExtensionKit.{0,0}]
    {S : Store.{0}} {D : ChartBook S}

namespace Deployment
variable {N : Ac.{0}} [Tensor N]
    {I : Type} {U : UFrame I} {s : SpoolData K}
    {G : TFun (U.spool fun _ => s) (FB C)}
    {P : PackOn D N} {J : TFun N K}
    (d : Deployment U s G P J)

theorem rank_adapter (h : Ready U s G) (X) :
    d.L.B.W.rank (d.adapter X) = (U.spoolMass (fun _ => s)).mass X := by
  rw [← d.L.dock.rank_eq, ← h.ranks]
  change rank (d.adapter.seq d.L.F) X = _
  rw [d.along]

theorem rank_enter (h : Ready U s G) (X) :
    d.L.B.W.rank (d.L.enter X) = s.mass X := by
  rw [← d.diagonal]
  refine (d.rank_adapter h (U.spoolDiagonal s X)).trans ?_
  exact tendsto_nhds_unique (U.tendsto_spoolMass (fun _ => s) _) tendsto_const_nhds

end Deployment

theorem Landing.exhibits_enter {P : PackOn D K}
    (L : Landing C P (TFun.id K)) (h : L.label.Exhibits) :
    ∃ l : L.dock.Label L.enter P, l.ρ = L.label.ρ ∧ l.Exhibits := by
  let goal (F) := ∃ l : L.dock.Label F P, l.ρ = L.label.ρ ∧ l.Exhibits
  change goal L.enter
  rw [← TFun.id_seq L.enter]
  exact ⟨L.label, rfl, h⟩

theorem Landing.label_enter {P : PackOn D K}
    (L : Landing C P (TFun.id K)) :
    ∃ l : L.dock.Label L.enter P, l.ρ = L.label.ρ := by
  let goal (F) := ∃ l : L.dock.Label F P, l.ρ = L.label.ρ
  change goal L.enter
  rw [← TFun.id_seq L.enter]
  exact ⟨L.label, rfl⟩

end OAI.NumberTheory.Langlands.Low
