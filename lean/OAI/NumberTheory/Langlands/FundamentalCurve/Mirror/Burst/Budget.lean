module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst.Deficit
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Apply the deficit comparison to a cut which pre-pulses preserve.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst

open scoped Ac
open Recording

variable {τ : Type*} {C : Ac} [Abel C] [Measured C] [LengthComplete C]
variable {d : ℕ} {X Y : C}

/-- Full capacity on an invariant cut (lower bound). -/
lemma le_cap (p : Burst τ X d) (U : Sb X)
    (h : ∀ i t, (p.pulse i t).push U ≤ U) : d * rk U ≤ p.cap U := by
  let V : Sb (copies (Fin d) X) := Sb.prodPi fun _ => U
  have sub : V ≤ p.tests U := by
    refine le_iInf fun t => Sb.prodPi_le_iff.mpr fun i => ?_
    rw [← Mor.seq_pull, eval, bipro.incl_desc]
    exact Mor.push_le_iff.mp (h i t)
  calc
    _ = (len C).sb V := by
      unfold V
      rw [Length.sb_prodPi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ ≤ _ := (len C).sb_mono sub

lemma le_cap_tensor [SemTensor C] [TensorRightExact C]
    (s : Burst τ Y d) (U : Sb X) :
    d * rk (U.tensor (⊤ : Sb Y)) ≤ (s.map (tLeft X)).cap (U.tensor ⊤) := by
  apply le_cap
  intro i t
  change (aid X ⊗ₐ s.pulse i t).push _ ≤ _
  rw [Sb.push_tensor, Mor.aid_push]
  exact Sb.tensor_mono le_rfl le_top

variable {Z : Type} [Fintype Z] [LinearOrder Z] {n : Z → ℕ}

/-- If the grading is balanced on pulse lengths, sum of upper bids ≥0. -/
lemma budget {P : Layers X Z} (hP : P.Valid) (p : Burst τ X d) (U : Sb X)
    (hU : d * rk U ≤ p.cap U)
    (hbal : ∑ z, n z * len C (P.obj z) = d * len C X)
    (t : Z → ℝ)
    (h : ∀ z, ∃ b : Burst τ (P.obj z) (n z), p.Lifts b (P.inc z) (P.read z) ∧
      b.cap (P.cut z U) ≤ d * rk (P.cut z U) + t z) :
    0 ≤ ∑ z, t z := by
  choose b hl hb using h
  have len_copies (W : C) (m : ℕ) :
      len C (copies (Fin m) W) = m * len C W := by
    rw [copies, Length.apply_bipro]
    simp
  have e := deficit hl U
  simp only [len_copies, Finset.sum_sub_distrib, hbal, sub_le_sub_iff_left] at e
  have lower := hU.trans e
  have lower' := lower.trans (Finset.sum_le_sum (fun z _ => hb z))
  have sum_cut : ∑ z, rk (P.cut z U) = rk U := hP.sum_sb_cut U (len C)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cut] at lower'
  exact nonneg_of_le_add_right lower'

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
