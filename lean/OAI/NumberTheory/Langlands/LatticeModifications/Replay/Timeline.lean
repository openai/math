module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Reed
public import OAI.NumberTheory.Langlands.Recording.Layers
import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal

/-! # Layer totals -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

open Fock

variable {E : Ac.{0}} [Abel E] {d : E → ℝ}

lemma adds_bottom (hd : Adds d) (T : E) : d (⊥ : Sb T).obj = 0 := by
  let S : Sb T := ⊥
  have h : ShortExactA S.incl (aid T) := {
    monic := S.incl_monic
    epic := by intro x; exact ⟨x, by simp⟩
    exact := by rw [ExactA.iff_range]; ext; simp [S]
  }
  exact add_right_cancel ((hd h).symm.trans (zero_add _).symm)

lemma adds_equiv (hd : Adds d) {X Y : E} {f : Mor X Y} (m : f.Monic) (e : f.Epic) :
    d X = d Y := by
  simpa [Mor.monic_iff_ker.mp m, adds_bottom hd] using hd (from_epi e)

lemma sum_adds {T : E} {L : Type} [Fintype L] [LinearOrder L]
    {P : Layers T L} (v : P.Valid) (hd : Adds d) :
    ∑ l, d (P.obj l) = d T := by
  have s (X : E) : d (⊤ : Sb X).obj = d X :=
    adds_equiv hd (Sb.incl_monic _) (Mor.epic_iff_range.mpr (Sb.range_incl _))
  simpa only [v.cut_top,s] using v.sum_cut ⊤ d (adds_bottom hd T) (fun k => hd k)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
