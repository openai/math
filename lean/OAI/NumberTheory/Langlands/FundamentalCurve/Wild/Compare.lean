module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
# Interval comparison by extension from the right
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.Wild

open Set Function
open scoped ENNReal Pointwise

/-- Comparison on intervals by comparison on a short interval to the left
of each point. -/
lemma le_of_short {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ → ℝ≥0∞}
    (bound : ∀ {c d}, a ≤ c → c ≤ d → d ≤ b → F c d ≤ ENNReal.ofReal (d - c))
    (split : ∀ {c d}, a ≤ c → c ≤ d → d ≤ b →
      F c b = F c d + F d b ∧ G c b = G c d + G d b)
    (step : ∀ {d}, a < d → d ≤ b → ∃ c ∈ Ico a d, F c d ≤ G c d) :
    F a b ≤ G a b := by
  let S := {d ∈ Icc a b | F d b ≤ G d b}
  have hs : a ∈ lowerBounds S := fun _ h => h.1.1
  have hb : b ∈ S := ⟨⟨hab,le_rfl⟩,(bound hab le_rfl le_rfl).trans (by simp)⟩
  obtain ⟨d,hd⟩ : ∃ d, IsGLB S d := ⟨_,isGLB_csInf ⟨b,hb⟩ ⟨a,hs⟩⟩
  have had := hd.2 hs
  have hdb := hd.1 hb
  have he : F d b ≤ G d b := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hp : 0 < (ε : ℝ) := hε
    obtain ⟨x,hx,hdx,hx'⟩ := hd.exists_between (lt_add_of_pos_right _ hp)
    obtain ⟨h,h'⟩ := split had hdx hx.1.2
    rw [h,h', add_comm _ (ε : ℝ≥0∞)]
    have : F d x ≤ (ε : ℝ≥0∞) :=
      (bound had hdx hx.1.2).trans
        (by simpa using ENNReal.ofReal_le_ofReal (show x - d ≤ ε by linarith))
    exact add_le_add this (hx.2.trans le_add_self)
  rcases had.eq_or_lt with rfl | had
  · exact he
  obtain ⟨c,⟨hac,hcd⟩,hc⟩ := step had hdb
  have : c ∈ S := by
    refine ⟨⟨hac,hcd.le.trans hdb⟩,?_⟩
    obtain ⟨h,h'⟩ := split hac hcd.le hdb
    rw [h,h']
    exact add_le_add hc he
  exact (hcd.not_ge (hd.1 this)).elim

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
