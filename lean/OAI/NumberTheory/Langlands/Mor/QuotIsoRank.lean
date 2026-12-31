module

public import OAI.NumberTheory.Langlands.Mor.QuotIso
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# Isomorphism on quotients, rank consequences

Use whenever the arrow has the gap adjunction property (e.g. measured categories).
Convenient also for ranks only defined on certain objects.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Mor

open scoped Ac

variable {C : Ac} [Abel C] {X Y : C} [Ranked (Sb X)] [Ranked (Sb Y)]
  {f : Mor X Y} {a : Sb X} {b : Sb Y}

/-- Adjointness in rank. -/
def GapAdj (f : Mor X Y) : Prop :=
  ∀ u v, gap (f.push u) v = gap u (f.pull v)

theorem GapAdj.quotIso (h : f.GapAdj) (hle : f.push a ≤ b) (hr : f.range ⊔ b = ⊤)
    (hk : rk (⊤ : Sb X) - rk a ≤ rk (⊤ : Sb Y) - rk b) :
    f.QuotIso a b := by
  refine ⟨Eq.symm (eq_of_le_of_rk_ge (push_le_iff.mp hle) ?_), hr⟩
  have e := h ⊤ b
  rw [gap_eq, push_top, hr, gap_eq, top_sup_eq] at e
  linarith

theorem GapAdj.of_pull (h : f.GapAdj) (hp : f.pull b = a)
    (hk : rk (⊤ : Sb Y) - rk b ≤ rk (⊤ : Sb X) - rk a) :
    f.QuotIso a b := by
  refine ⟨hp, eq_of_le_of_rk_ge le_top ?_⟩
  have e := h ⊤ b
  rw [gap_eq, push_top, hp, gap_eq, top_sup_eq] at e
  linarith

namespace QuotIso

variable {v w : Sb Y}

theorem gap_pull (h : f.QuotIso a b) (hadj : f.GapAdj) (hv : b ≤ v) (hw : b ≤ w) :
    gap (f.pull v) (f.pull w) = gap v w := by
  rw [← hadj, gap_eq, gap_eq]
  congr 1
  congr 1
  exact (congrArg (f.push (f.pull v) ⊔ ·) (sup_eq_right.mpr hw).symm).trans
    (by rw [← sup_assoc, h.push_pull hv])

theorem rk_sub (h : f.QuotIso a b) (hadj : f.GapAdj) (hv : b ≤ v) :
    rk (f.pull v) - rk a = rk v - rk b := by
  have e := h.gap_pull hadj hv le_rfl
  rwa [gap_eq, gap_eq, h.pull, sup_eq_left.mpr hv, sup_eq_left.mpr (h.pull_le hv)] at e

theorem rk_top_sub (h : f.QuotIso a b) (hadj : f.GapAdj) :
    rk (⊤ : Sb X) - rk a = rk (⊤ : Sb Y) - rk b := by
  simpa only [pull_top] using h.rk_sub hadj le_top

theorem pull_eq (h : f.QuotIso a b) (hadj : f.GapAdj) (hv : b ≤ v)
    {u : Sb X} (hle : f.push u ≤ v) (hr : rk v - rk b ≤ rk u - rk a) :
    f.pull v = u :=
  Eq.symm (eq_of_le_of_rk_ge (push_le_iff.mp hle) (by linarith [h.rk_sub hadj hv]))

end QuotIso
end OAI.NumberTheory.Langlands.Mor
