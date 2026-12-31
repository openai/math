module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
For two rational cuts, consider the height defect (saturation loss)
remaining after accounting for a fixed evaluation window.
Like the full defect, the remainder is nonnegative and monotone on
pairs spanning the whole bundle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac

variable {R : Arith} {A : R.Bundle} {v : R.Place} {p q p' q' : A.Cut}
  {s : Specialization v}

def heightDefect (A : R.Bundle) (p q : A.Cut) : ℝ :=
  (A.d ⊤).toReal + (A.d (p ⊓ q)).toReal - ((A.d p).toReal + (A.d q).toReal)

def remain (s : Specialization v) (d : ℝ) (A : R.Bundle) (p q : A.Cut) : ℝ :=
  heightDefect A p q - ∫ e, e.overlap s d A p q ∂v.law

private theorem diff_eq_aux {X Y : R.C} {f : Mor X Y} (hf : f.Epic) :
    R.deg X - R.deg Y = R.deg f.ker.obj := by
  rw [sub_eq_iff_eq_add]
  exact R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩

private theorem reduce_mono (v : R.Place) (a b : ℝ)
    {X Y : R.C} [IsTorsion X] {f : Mor X Y} (hf : f.Epic) :
    R.deg Y - R.deg (v.reduce a b Y) ≤ R.deg X - R.deg (v.reduce a b X) := by
  obtain ⟨he,hg⟩ := v.reduce_rightExact a b f.exact_ker hf
  suffices R.deg (v.reduce a b X) - R.deg (v.reduce a b Y) ≤ R.deg X - R.deg Y by linarith
  rw [diff_eq_aux hf, diff_eq_aux hg, ← he.range]
  apply le_trans _ (v.deg_reduce_le_deg a b f.ker.obj)
  rw [← sub_nonneg, diff_eq_aux ((v.reduce a b).map f.ker.incl).factor_epic]
  exact R.deg_nonneg _

private theorem rec_ok (hp : A.Rational p) (hq : A.Rational q) :
    OverlapRecord A p q (A.sat p ⊔ A.sat q).quot :=
  ⟨hp,hq,⟨IsoA.refl _⟩⟩

theorem remain_eq (hs : s.Rat) (hw : v.weight = 1) (d : ℝ)
    (hp : A.Rational p) (hq : A.Rational q) :
    remain s d A p q = R.deg (A.sat p ⊔ A.sat q).quot -
      R.deg (v.reduce (-d) 0 (A.sat p ⊔ A.sat q).quot) := by
  unfold remain heightDefect
  congr 1
  · rw [hp.d_eq, hq.d_eq, (hp.inf hq).d_eq, hp.sat_inf hq, Bundle.d_top, Arith.deg_quot]
    simp only [EReal.toReal_coe, Bundle.deg]
    linarith [R.deg_sup_add_deg_inf (A.sat p) (A.sat q)]
  · simp_rw [← (rec_ok hp hq).trace _ hs, Place.Eval.trace]
    rw [v.integral_len (v.isLocal_reduce ..), Place.len, hw, div_one]

theorem remain_nn (hs : s.Rat) (hw : v.weight = 1) (d : ℝ)
    (hp : A.Rational p) (hq : A.Rational q) (ht : p ⊔ q = ⊤) :
    0 ≤ remain s d A p q := by
  rw [remain_eq hs hw _ hp hq, sub_nonneg]
  have := (rec_ok hp hq).isTorsion ht
  exact v.deg_reduce_le_deg _ _ _

theorem remain_mono (hs : s.Rat) (hw : v.weight = 1) (d : ℝ)
    (hp : A.Rational p) (hq : A.Rational q)
    (hp' : A.Rational p') (hq' : A.Rational q')
    (ht : p' ⊔ q' = ⊤) (le₁ : p' ≤ p) (le₂ : q' ≤ q) :
    remain s d A p q ≤ remain s d A p' q' := by
  rw [remain_eq hs hw _ hp hq, remain_eq hs hw _ hp' hq']
  have := (rec_ok hp' hq').isTorsion ht
  exact reduce_mono _ _ _ (Sb.quotOfLE_epic (sup_le_sup
    ((hp'.sat_le_sat hp).2 le₁) ((hq'.sat_le_sat hq).2 le₂)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
