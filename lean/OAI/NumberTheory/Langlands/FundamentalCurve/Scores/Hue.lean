module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores

/-!
# A depth bound including strictness away from compact points
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

@[expose] public section

variable {G : Ground} {A : Arena G} {L : Type}

/-- Compact profile, strict (depth nonnegative) on wandering points. -/
structure Hue (s : Scores A L) (x : L) (p : G.Pt → ℝ) : Prop where
  rat : s.rat x
  depth (v) : p v ≤ s.depth (A.inc v) x
  wand (w) : A.Wandering w → 0 ≤ s.depth w x

namespace Hue
variable {s : Scores A L} {x : L} {p q : G.Pt → ℝ}

lemma mono (h : s.Hue x p) (k : q ≤ p) : s.Hue x q :=
  ⟨h.rat,fun v => (EReal.coe_le_coe_iff.mpr (k v)).trans (h.depth v),h.wand⟩

lemma strict (h : s.Hue x p) (k : 0 ≤ p) : s.Strict x := by
  refine ⟨h.rat, fun w => ?_⟩
  by_cases hw : w ∈ Set.range A.inc
  · obtain ⟨v,rfl⟩ := hw
    simpa using (h.mono k).depth v
  · exact h.wand _ hw

end Hue

/-- Unit with two-way depths. -/
def Sounds [Monoid L] (s : Scores A L) (u : Lˣ) (p q : G.Pt → ℝ) : Prop :=
  s.Hue u p ∧ s.Hue ↑(u⁻¹) (-q)

lemma Sounds.adjust [Monoid L] {s : Scores A L} {u : Lˣ} {p q r t}
    (h : s.Sounds u r t) (hp : p ≤ r) (hq : t ≤ q) :
    s.Sounds u p q := ⟨h.1.mono hp,h.2.mono (neg_le_neg hq)⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Scores
