module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.StageSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GridEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.NcfAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.EffCube

/-! # Effective stages -/

public section
open AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.Effective.StageEff

open MumfordTate.M

lemma display_stage (S : Stage) : Nonempty (StageRep S) := by
  obtain ⟨idx,h⟩ := SimpleIndex.exists_rep S.ι
  exact ⟨{ idx := idx, frame := Classical.ofNonempty, simple := h }⟩

@[effect] lemma anchors [ESABase] :
    Can (ALL (L : LineGeometry ℚ) [AGFrame L.curve],
      lineGeometryData L ⟶ₑ INPUT a, semi (L.Anchors a)) := by
  eff_intro' L a
  let P := L.line.poles (algebraMap ℚ ℂ)
  rw [show L.Anchors a ↔
    (∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ L.d = X * Q.map (algebraMap ℤ ℚ)) ∧
    2 ≤ P.card ∧ 0 < a ∧ 10 * a ≤ 1 ∧
    ∀ z ∈ P, z ≠ 0 → 10 * (a : ℝ) < ‖z‖ from
    ⟨fun ⟨s,c,p,m,h⟩ => ⟨s,c,p,m,h⟩, fun ⟨s,c,p,m,h⟩ => ⟨s,c,p,m,h⟩⟩]
  eff_have : esa (fun z => z ∈ P)
  · esa_eff
  eff_have := sa_card_finset ℂ P
  · eff
  · eff
  · eff
  eff_have : getE L.d
  · unfold LineGeometry.d; eff
  esa_eff [esa.decide]

variable [CellAPI] [NcfAPI]

lemma enum_stage [ESABase] : Can (enumerate DStage) := by
  let mk (n : ℕ) (i : SIndex) (C : DNcfLine (Cube (Fin n)) i ℚ)
      (r : ℕ) (b : C.obj.Beacon r) (a : {a // C.obj.Anchors a}) : DStage :=
    { stage := ⟨n,i,C.obj,r,b,a.val,a.property⟩
      rep := { idx := i.rep, frame := C.frame, simple := i.simple } }
  eff_enum fun p : Σ (n : ℕ) (i : SIndex) (C : DNcfLine (Cube (Fin n)) i ℚ)
      (r : ℕ) (_ : C.obj.Beacon r), {a // C.obj.Anchors a} =>
    mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  · rintro @⟨S,rep⟩
    exact ⟨⟨S.n,⟨S.ι,StageRep.simple (S := S)⟩,⟨S.C⟩, S.r,S.beacon,S.a,S.anchor⟩, rfl⟩
  · eff
  · eff_intro p
    eff_change getE p.1 ∧ₑ finData p.2.1 ∧ₑ getE p.2.2.1 ∧ₑ
      getE p.2.2.2.1 ∧ₑ getE p.2.2.2.2.1 ∧ₑ getE p.2.2.2.2.2
    eff

private lemma pt :
    Can (ESTAGE S, getE (S.ptChart (S.at_aff S.a))) := by
  unfold Stage.ptChart Stage.ptChartCart Stage.fiberCart NcfLine.fiberCart NcfLine.chartCart
  eff (full)

theorem assemblyStep [ESABase] : StageEff where
  display := display_stage
  enum := enum_stage
  fortified := by eff
  base := by
    eff_intro' S
    eff_change getE S.C.line ∧ₑ getE S.a
    eff
  chart := by eff
  atChart := by eff
  atPt := by eff
  ptChart := pt

end OAI.NumberTheory.Transcendence.Effective.StageEff
