module
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.HasPatterns.PatternMap

/-! # Using partial lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands
open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

namespace Ready

variable (r : l.Ready X)
include r

theorem tensor_app {t x} (h : PSquare.Via t x) (Y) :
    (l.tensor t).app Y = (U.dec Y).tsq (fun i => Square.map (l.formsAt Y) (x i)) :=
  r.patterns.via h Y

theorem has (a) : U.ext.Has (l.label a) := by
  obtain ⟨d,h⟩ := r.localLift a.1 a.2
  intro Y
  obtain ⟨f⟩ := r.reaches Y
  change U.ext.Lifts ((l.tensor a.1).app Y) _
  rw [← (l.tensor a.1).natural f]
  exact h.lifted.lifts.res f

theorem globalLift {a} (ha : a ∈ l.domain) :
    U.ext.Global (l.label a) (l.emit a) := by
  intro Y
  obtain ⟨f⟩ := r.reaches Y
  rw [← (l.label a).1.natural f, ← (l.emit a).natural f]
  exact (r.presented ha).lifted.res f

end Ready

open Filter Topology in
omit [Lattice P] in
theorem Unary.converges (h : l.Unary) (x y) :
    U.family.Converges (fun i => l.forms (x i)) (l.forms y) ↔ Tendsto x atTop (𝓝 y) := by
  simp only [Deco.Family.Converges, ← map_sub, h.small]
  exact tendsto_sub_nhds_zero_iff

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  {U' : Setup D' P'} {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {l' : U'.Leaf V'} {c : U.Compare U' F φ} {g : V →L[ℝ] V'}

theorem Transports.tensor {X'} (h : l.Transports l' c g)
    (r : l.Ready X) (r' : l'.Ready X') (t) :
    (decMor _ c.mapping).sections (l.tensor t) = l'.tensor (PSquare.map g t) :=
  r.patterns.transport r'.patterns _ g h.forms t

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
