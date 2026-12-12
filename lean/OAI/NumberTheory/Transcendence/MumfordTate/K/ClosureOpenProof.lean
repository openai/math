module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureOpen
public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueSupply
public import OAI.NumberTheory.Transcendence.MumfordTate.K.ScopeDefs
import Mathlib.GroupTheory.Index

/-! # Openness: relative algebraic closure from K-closure and adelic characterization -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K.Closure

open Groups Deep

theorem OpenCriterion.assemblyStep (c : ClosureTheorem) (s : LiftScope)
    [J.PiCoverageTheory] (j : J.IntrinsicSupply) [AbsoluteComparison] :
    OpenCriterion := by
  change CategoryResult HGeometric at c
  intro L _ n _ _ Y hY X
  have hx : HGeometric X := (s.objects X).2 ⟨L, inferInstance, Y, hY, rfl⟩
  have he : X.group = Y.mt RI.hod := (c.interpretation.comparison hx).group_eq
  have h := c.each hx
  have hi : J.Intrinsic Y := j comparisonPP Y hY
  have ho : J.IntrinsicOpen Y ↔ J.HodgeMaximal X.group (mu X) := by rw [he]; exact hi.1
  have hc (F : Root.Frame X.group) : J.IntrinsicOpen Y ↔ F.dGroup (mu X) = ⊤ :=
    ho.trans ((J.PiCoverageTheory.general h.hodge.generates).maximal F)
  refine ⟨hx, he, h.hodge.frame, hc, fun hopen => le_antisymm ?_ h.extension.le_base⟩
  obtain ⟨F⟩ := h.hodge.frame
  apply IntermediateField.relfinrank_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  have e : (F.dGroup (mu X)).index = 1 := by rw [(hc F).1 hopen]; exact AddSubgroup.index_top
  exact (h.extension.degree F).2.trans (dvd_of_eq e)

end OAI.NumberTheory.Transcendence.MumfordTate.K.Closure
