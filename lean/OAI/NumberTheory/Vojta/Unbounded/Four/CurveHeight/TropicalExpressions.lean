module

public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
# Tropical transfer on a fixed curve: expressions

We ultimately compare expressions involving logs of absolute values, addition/subtraction
and maximum. Compute their "slopes" at points of the curve by replacing logs by
negative orders of vanishing. This file packages expressions as the relation `Tropical D L`
between slope `D` (a divisor!) and evaluated function `L`, and gives basic properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [Algebra K F]

/-- Slopes and evaluated function correspond. -/
inductive Tropical : Divisor F → (Place F → Emb K → ℝ) → Prop
  | zero : Tropical 0 0
  | of_ne_zero {x : F} : x ≠ 0 → Tropical (-divs x) (ld x)
  | sub {d e L M} : Tropical d L → Tropical e M → Tropical (d - e) (L - M)
  | sup {d e L M} : Tropical d L → Tropical e M → Tropical (d ⊔ e) (L ⊔ M)

namespace Tropical

variable {d e : Divisor F} {L M : Place F → Emb K → ℝ}

lemma light (h : Tropical d L) (P : Place F) : Emb.light (L P) := by
  induction h with
  | zero => exact Emb.light_zero
  | of_ne_zero => exact Emb.light_log _
  | sub _ _ ih jh => exact ih.sub jh
  | sup _ _ ih jh => exact ih.max jh

lemma neg (h : Tropical d L) : Tropical (-d) (-L) := by
  simpa only [zero_sub] using zero.sub h

lemma add (h : Tropical d L) (g : Tropical e M) : Tropical (d + e) (L + M) := by
  simpa only [sub_neg_eq_add] using h.sub g.neg

lemma inf (h : Tropical d L) (g : Tropical e M) : Tropical (d ⊓ e) (L ⊓ M) := by
  simpa only [neg_sup, neg_neg] using (h.neg.sup g.neg).neg

lemma nsmul (h : Tropical d L) (n : ℕ) : Tropical (n • d) (n • L) := by
  induction n with
  | zero => simp [Tropical.zero]
  | succ _ ih => simpa only [succ_nsmul] using ih.add h

lemma zsmul (h : Tropical d L) (n : ℤ) : Tropical (n • d) (n • L) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (h.nsmul (n+1)).neg

lemma sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {d : ι → Divisor F}
    {L : ι → Place F → Emb K → ℝ} (h : ∀ i, Tropical (d i) (L i)) :
    Tropical (s.sup' hs d) (s.sup' hs L) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i
  | cons i s hi hne ih => simpa only [Finset.sup'_cons hne] using (h i).sup ih

end Tropical

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
