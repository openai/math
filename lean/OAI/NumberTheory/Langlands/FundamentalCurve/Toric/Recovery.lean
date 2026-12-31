module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DueProfit
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope

/-!
# Denominator recovery by a second HN cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

@[implicit_reducible]
def raised (v : R.Place) (T : ℝ) (A : R.Bundle) (X : A.Cut) : R.Bundle :=
  (v.canSpec.strip 0 T A X).form.rep

@[implicit_reducible]
def lowered (v : R.Place) (T : ℝ) (A : R.Bundle) (X : A.Cut) : R.Bundle :=
  restricted v T A (sp v T A X)

namespace Period

variable {v : R.Place} {T : ℝ} [v.canSpec.Good] {A B C : R.Bundle}
variable (p : Period v T)
include p

theorem integral {f : Mor C.gen (A.tensor B).gen} {x : A.Cut} {y : B.Cut} {z : C.Cut}
    (hf : C.Integral (A.tensor B) f)
    (h : f.push z ≤ x.tensor ⊤ ⊔ (⊤ : A.Cut).tensor y) :
    (lowered v T C z).Integral ((lowered v T A x).tensor (raised v T B y)) f := by
  have e := v.canSpec.integral_strip_generic (-T) 0 C (A.tensor B) hf h
  rw [v.canSpec.strip_cross, ← v.canSpec.strip_tensor_zero] at e

  rw [← Bundle.integral_form, ← Bundle.tensor_form]
  unfold lowered restricted raised
  rw [Form.form_rep, Form.form_rep, Form.form_rep, ← Mor.seq_aid f]
  refine e.seq ((Form.le_iff ..).mp ?_)
  change _ ≤ ((v.canSpec.strip (-T) 0 A x).tensor (v.canSpec.strip 0 T B y))
  refine sup_le (Place.Lat.tensor_mono le_rfl (v.canSpec.strip_nonneg p.pos.le _ _)) ?_
  have j := v.canSpec.scalar_tensor_strip 0 T (-T) A B y
  rw [zero_add, add_neg_cancel] at j
  rw [← j]
  exact Place.Lat.tensor_mono
    (by simpa [min_eq_left (neg_nonpos.mpr p.pos.le)] using v.canSpec.strip_lower (-T) 0 A x)
    le_rfl

variable [Compatible R]

lemma lowered_net (x : A.Cut) (t : ℝ) :
    let L := lowered v T A x
    let u := L.hn.ge t
    A.d u = ↑(L.degree.profit t + t * rk u + gap (sp v T A u) (sp v T A x)) := by
  intro L u
  have h : L.degree.net t u = _ := L.degree.net_hn_ge t
  rw [Degree.net, Bundle.degree_apply, show L.d u = _ from p.d_restricted (sp v T A x) u] at h
  calc
    _ = A.d u + ↑(-gap (sp v T A u) (sp v T A x)) - ↑(t * rk u) +
        ↑(t * rk u) + ↑(gap (sp v T A u) (sp v T A x)) := by
          rw [sub_eq_add_neg, add_assoc _ (-_), ← EReal.coe_neg,
            ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, add_assoc,
            ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    _ = _ := by rw [h, ← EReal.coe_add, ← EReal.coe_add]

theorem recover_rank (n : A.Neutral) (x : A.Cut) {ε : ℝ} (e : 0 ≤ ε) (e' : ε ≤ 1/2) :
    ε * T * (rk x - rk ((lowered v T A x).hn.ge (-T * ε))) ≤
      dueMin v T A (sp v T A x) := by
  let u := (lowered v T A x).hn.ge (-T * ε)
  have h := n.nonpos u
  rw [p.lowered_net x (-T * ε), EReal.coe_nonpos] at h
  have j := p.recover n (le_refl (sp v T A x)) e e'
  rw [p.rk_sp] at j
  change _ ≤ (lowered v T A x).degree.profit _ at j
  linarith only [h, j, gap_nonneg (sp v T A u) (sp v T A x)]

theorem raised_rank (n : A.Neutral) {x : A.Cut} {c : ℝ} (h : ((-c : ℝ) : EReal) ≤ A.d x)
    (t : ℝ) : t * (rk ((raised v T A x).hn.ge t) - rk x) ≤ c := by
  let L := raised v T A x
  let u := L.hn.ge t
  let s := v.canSpec.sp 0 T A
  have net (y) : L.degree.net t y = A.d y + ↑(rk (s y ⊓ s x) - t * rk y) := by
    rw [Degree.net, Bundle.degree_apply]
    change (v.grow 0 T A (s x)).form.d y - _ = _
    rw [v.canSpec.d_grow, min_eq_left p.pos.le, mul_zero, zero_add, p.one, one_mul,
      p.len, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
    rfl
  have k := calc
    (↑(-c + (rk (s x) - t * rk x)) : EReal) ≤ L.degree.net t x := by
      rw [net, inf_idem, EReal.coe_add]
      exact add_le_add h le_rfl
    _ ≤ L.degree.net t u := (L.degree.net_le_profit t x).trans_eq (L.degree.net_hn_ge t).symm
    _ ≤ ↑(rk (s x) - t * rk u) := by
      rw [net, ← zero_add (↑(rk (s x) - t * rk u) : EReal)]
      exact add_le_add (n.nonpos _) (EReal.coe_le_coe_iff.mpr
        (tsub_le_tsub_right (rk_mono inf_le_right) _))
  rw [EReal.coe_le_coe_iff] at k
  change t * (rk u - _) ≤ _
  linarith only [k]

open MeasureTheory Set in
omit p in
theorem tensor_rank (A B : R.Bundle) (a b : ℝ) :
    rk ((A.tensor B).hn.ge (a+b)) ≤ rk (A.hn.ge a) * B.rank + A.rank * rk (B.hn.ge b) := by
  rw [← Score.law_real_Ici]
  change (A.tensor B).slope.real _ ≤ _
  rw [Compatible.convolution, Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  have h : (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Ici (a+b) ⊆
      Ici a ×ˢ univ ∪ univ ×ˢ Ici b := by
    rintro ⟨x,y⟩ (h : a+b ≤ x+y)
    rcases le_total a x with h' | h'
    · exact .inl ⟨h',trivial⟩
    · exact .inr ⟨trivial,show b ≤ y by linarith⟩
  refine (measureReal_mono h).trans ((measureReal_union_le ..).trans ?_)
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  simp only [← measureReal_def, Bundle.slope, Score.law_real_Ici, Score.law_real_univ, Sb.rk_top]
  exact le_rfl

omit p [Compatible R] in
theorem codim_push {f : Mor B.gen A.gen} (h : f.Epic) (x : B.Cut) :
    A.rank - rk (f.push x) ≤ B.rank - rk x := by
  have e := f.gap_push ⊤ x
  rw [f.push_top, h.range, gap, gap, top_inf_eq, top_inf_eq, Sb.rk_top, Sb.rk_top] at e
  exact e

/-- Recover rank in the active register if a high-rank signal with cheap
lifting due lands in active support modulo a passive denominator. Proof:
the HN cut of the lifted signal is still high-rank; push it into the tensor
of lowered active and raised denominator bundles, then take slope tails. -/
theorem denominator (nb : B.Neutral) (nc : C.Neutral)
    {f : Mor C.gen (A.tensor B).gen} {x : A.Cut} {y : B.Cut} {z : C.Cut}
    (hf : C.Integral (A.tensor B) f) (he : f.Epic)
    (h : f.push z ≤ x.tensor ⊤ ⊔ (⊤ : A.Cut).tensor y)
    {c : ℝ} (hy : ((-c : ℝ) : EReal) ≤ B.d y)
    {ε : ℝ} (e : 0 ≤ ε) (e' : ε ≤ 1/2)
    (budget : dueMin v T C (sp v T C z) + A.rank * c <
      ε * T * (A.rank * (B.rank - rk y) - (C.rank - rk z))) :
    0 < rk ((lowered v T A x).hn.ge (-(2 * ε) * T)) := by
  by_contra! contra
  let u := (lowered v T C z).hn.ge (-T * ε)
  let r := rk ((raised v T B y).hn.ge (ε * T))
  have recov : ε * T * (rk z - rk u) ≤ _ := p.recover_rank nc z e e'
  have lift := rk_mono ((p.integral hf h).hn (-T * ε))
  change rk (f.push u) ≤ _ at lift
  conv_rhs at lift => rw [show -T * ε = -(2 * ε) * T + ε * T by ring]
  have slope := lift.trans (tensor_rank ..)
  rw [le_antisymm contra (rk_nonneg _), zero_mul, zero_add] at slope
  change rk (f.push u) ≤ A.rank * r at slope

  have push := codim_push he u
  rw [show (A.tensor B).rank = A.rank * B.rank from R.rank_tensor ..] at push
  have cod := (sub_le_sub_left slope _).trans push
  have den : ε * T * (r - rk y) ≤ c := p.raised_rank nb hy _
  have nn : 0 ≤ A.rank := R.rank_nonneg _
  linarith only [recov, mul_le_mul_of_nonneg_left cod (mul_nonneg e p.pos.le),
    mul_le_mul_of_nonneg_left den nn, budget]

end Period
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
