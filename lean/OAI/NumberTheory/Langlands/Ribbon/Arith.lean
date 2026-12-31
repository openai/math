module
public import OAI.NumberTheory.Langlands.RibbonBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Valid ribbons in an arithmetic category -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon
open ArithmeticIntersections
open scoped Ac

variable {R : Arith}

abbrev bun (I : Ribbon R.B) (e : ℝ) : R.Bundle := I.obj e

/-- Coherent neutral ribbons, indexed by energy (negative log rank). -/
structure Valid (I : Ribbon R.B) : Prop where
  neutral (e : ℝ) : (I.bun e).Neutral
  rank (e : ℝ) : (I.bun e).rank = Real.exp (-e)

theorem Valid.exists_rank {I : Ribbon R.B} (h : I.Valid) {a : ℝ} (ha : 0 < a) :
    ∃ A : R.Bundle, A.Neutral ∧ A.rank = a :=
  ⟨I.bun (-Real.log a), h.neutral _, by rw [h.rank, neg_neg, Real.exp_log ha]⟩

def cancelObjIso (I : Ribbon R.B) (e : ℝ) :
    IsoA ((I.bun e).tensor (I.bun (-e))).obj R.unit.obj :=
  R.obj.iso (I.cancelIso e)
