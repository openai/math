module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps

import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Precision controls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link Real
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {A B C D : Type} {X Y Z W : Reg R}
variable [Finite A] [Finite B] [Finite C] [Finite D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

omit [Finite B] [Nonempty B] in
lemma fuzz_self (w : ℝ) (f : A → B) : fuzz w f f = 0 := by
  have : (FinLaw.unif A).condEntropy f f = 0 := by
    rw [FinLaw.condEntropy_eq_zero_iff]
    intro _ _ _ _ h; exact h
  simp [fuzz, this]

namespace Ink
variable (i : Ink T) [i.Good] (p : Leaf T A X) {g : A → B}

lemma err_dist (h : Fair g) (F G) : BS.d F G ≤ i.err p g F + i.err p g G := by
  simpa only [fuzz_self, zero_add] using i.d_le_err p F G h h

lemma err_nonneg (h : Fair g) (F) : 0 ≤ i.err p g F := by
  have := i.err_dist p h F F
  rw [BS.d_self] at this
  linarith

lemma err_approx (g : A → B) {ε : ℝ} (h : 0 < ε) :
    ∃ pen, i.err p g (i.scan p g pen) ≤ ε := by
  let a := 8/ε
  have ha : 0 < a := by unfold a; positivity
  let l : Pen := ⟨max (volumeRate i.w B * a) 1, ε/2,
    lt_max_of_lt_right zero_lt_one, by positivity⟩
  refine ⟨l, (i.err_scan p g l ha (le_max_left ..)).trans ?_⟩
  have hb : exp (-a*l.cap/4) ≤ 1 := by
    rw [exp_le_one_iff, neg_mul, neg_div]
    exact neg_nonpos.mpr (by have := l.pos; positivity)
  rw [show 4/a = ε/2 by unfold a; field_simp; ring, show l.mesh = ε/2 by rfl]
  nlinarith
end Ink
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
