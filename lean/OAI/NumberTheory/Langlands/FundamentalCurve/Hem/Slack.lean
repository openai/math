module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Fold
import OAI.NumberTheory.Langlands.PPTerm.TermCospan
import OAI.NumberTheory.Langlands.CutsGap
import Mathlib.Tactic.Linarith

/-! Grade squeeze (part 2).

For a plain term (no inputs), how much of its value is in a prefix?
Computing it in the prefix itself may miss some of it, since existential
witnesses might lie outside the prefix. We'll bound the error simply by
a splitting defect on one arrow of bundles, fixed by the syntax.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open Watch

variable {C : Ac.{0}} {X : C} {S : RankPP C}

/-- Splitting defect on range lengths. -/
@[expose] public noncomputable def slack (A : S.Mark) (w : Arrow C) : ℝ :=
  w.len S - w.len (before A).rankPP - w.len (after A).rankPP

private lemma growth (p g h x : S.pred X) (le : h ≤ g) (inc : p ⊔ h ≤ x) :
    S.len (g ⊔ x) - S.len x ≤ S.len (p ⊔ g) - S.len (p ⊔ h) := by
  have k := S.mono.gap_antitone g inc
  rwa [S.len.gap_eq, S.len.gap_eq, sup_left_comm g p, sup_eq_left.mpr le] at k

public theorem share_le (u : Plain X) :
    ∃ w : Arrow C, ∀ (S : RankPP C) (A : S.Mark),
      share A (shape u S) ≤ score u (before A).rankPP + slack A w := by
  obtain ⟨Y, Z, f, g, e⟩ := u.exists_ppair
  refine ⟨⟨_, _, g⟩, fun S A => ?_⟩
  -- pp pair: f x = g z, with existential variable z.
  -- G vs H: image of g on the whole window vs on the prefix.
  let G := S.map g ⊤
  let H := S.map g (A Z)
  rw [share, score, shape, shape, e, e, before_len, slack, Arrow.len, Arrow.len,
    Arrow.len, before_len, after_len]
  change S.len (S.pre f G ⊓ A X) ≤ S.len (S.pre f (H ⊔ ⊥) ⊓ A X) +
    (S.len G - S.len (H ⊔ ⊥) - (S.len (G ⊔ A Y) - S.len (A Y)))
  rw [sup_bot_eq, inf_comm _ (A X), inf_comm _ (A X)]
  linarith only [S.len.exchange f (A X) G, S.len.exchange f (A X) H,
    growth (S.map f (A X)) G H (A Y) (S.map_mono _ le_top)
      (sup_le (A.stable f) (A.stable g))]

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
