module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System

/-!
# Notation for the level's wire system

Also used by diagonal lengths via the full level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
variable {X : B.R.N}

/-- Level wires. At full level this is also `T.unary`. -/
abbrev unary := L.D.sub.sys

open Classical in
/-- Accept an ambient wire cut as a unary-system cut
when available (dummy bottom otherwise). -/
def takeCut (x : B.R.wires.pred X) : L.unary.pred X :=
  if h : L.D.sub.mem x then ⟨x,h⟩ else ⊥

theorem takeCut_of_mem {x : B.R.wires.pred X} (h : L.D.sub.mem x) :
    L.takeCut x = ⟨x,h⟩ := dite_eq_left h

theorem incl_takeCut {x : B.R.wires.pred X} (h : L.D.sub.mem x) :
    L.D.sub.incl (L.takeCut x) = x := by rw [L.takeCut_of_mem h]; rfl

@[simp] theorem takeCut_incl (x : L.unary.pred X) :
    L.takeCut (L.D.sub.incl x) = x :=
  L.takeCut_of_mem (L.D.sub.incl_mem _)

/-- Constant (clear) subsystem. -/
def constants : L.unary.Sub :=
  L.D.action.fix Set.univ

theorem mem_constants {p : L.unary.pred X} :
    L.constants.mem p ↔ ∀ z, L.D.action.act z p = p := by
  simp only [constants, WireSys.RightAct.mem_fix, Set.mem_univ, true_implies]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
