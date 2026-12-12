module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Core
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Results
import OAI.NumberTheory.Transcendence.Groups.Hodge.System

/-! Assembly: the Hodge-theoretic inputs to G. -/

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate Matrix


public lemma Groups.RSys.IsMHS.tateOnLines
    {K : IntermediateField ℚ ℂ} {I : Type*} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys K I n} {h : HT → I} (hx : X.IsMHS h) : X.TateOnLines h := by
  intro v hv _ hs
  obtain ⟨a, ha⟩ := hx.T_line hv hs
  exact ⟨a, RSys.mem_hodgePiece.mp ha⟩

namespace MumfordTate.G

public theorem MTInterpretation.assemblyStep : MTInterpretation where
  hodge := MHS.isHodge_iff_mt
  sub := MHS.isSub_iff_mt
  endo := MHS.endo_iff_mt
  line := RSys.IsMHS.tateOnLines

public theorem CoreHodge.assemblyStep : CoreHodge where
  at_system hx := {
    exhausts := hx.exhausts
    defined_F := hx.defined_FdR 0
    line := hx.tateOnLines
    fixed := by
      intro v hv hw hf z
      rw [← hx.mhs_action]
      exact ((MHS.isHodge_iff_action (M := hx.mhs)).mp ⟨hv, hw, hf⟩).2 z
  }

end MumfordTate.G
end OAI.NumberTheory.Transcendence
