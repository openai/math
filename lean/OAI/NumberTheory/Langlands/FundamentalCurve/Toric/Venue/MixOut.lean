module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Paste
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Credit

/-!
# Reading a pasting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} {ι : Type} [Fintype ι] {p : ι → R.Place}

namespace Venue
variable (v : Venue p)
variable [Full R]

include v in
theorem paste_mean {A : R.Bundle} (h : A.Neutral) (x : ∀ i, (p i).Lat A) :
    (paste p A x).rep.hn.mean = ∑ i, (p i).weight * Ranked.rk (x i) := by
  rw [Bundle.hn, Degree.mean_hn, Degree.total, Bundle.degree_apply,
    Bundle.d_top, EReal.toReal_coe]
  change (paste p A x).deg = _
  rw [v.paste_deg, h.deg, zero_add]

include v in
lemma paste_bounded {A : R.Bundle} (h : A.Neutral) (x : ∀ i, (p i).Lat A) :
    (paste p A x).rep.hn.Bounded := by
  choose a b lo hi using fun i => (x i).near
  obtain ⟨l, hl⟩ := (Set.finite_range a).bddBelow
  obtain ⟨u, hu⟩ := (Set.finite_range b).bddAbove
  have Ll := v.lower (x := x) l (fun i =>
    show A.form.shift _ l ≤ (x i).form from
      le_trans (Form.shift_mono _ le_rfl (hl (Set.mem_range_self i))) (lo i))
  have Uu := v.upper (x := x) u (fun i =>
    show (x i).form ≤ A.form.shift _ u from
      le_trans (hi i) (Form.shift_mono _ le_rfl (hu (Set.mem_range_self i))))
  refine ⟨l,u,?_,?_⟩
  · intro t
    have k := Ll.hn (t-l)
    rw [Bundle.hn_eq_zero.mpr h, Mor.aid_push, v.fare_deg,
      show t-l- -l = t by ring] at k
    simpa only [show (0 : Score A.Cut) = Score.constant 0 from rfl,
      Score.ge_constant, sub_nonpos] using k
  · intro t
    have k := Uu.hn t
    rw [Bundle.hn_eq_zero.mpr h, Mor.aid_push, v.fare_deg] at k
    simpa only [show (0 : Score A.Cut) = Score.constant 0 from rfl,
      Score.ge_constant, sub_nonpos] using k

def out (A : Reg R) (x : ∀ i, (p i).Lat A.b) : BS A :=
  ⟨_, v.paste_bounded A.neutral x⟩

lemma out_mean (A : Reg R) (x : ∀ i, (p i).Lat A.b) :
    (v.out A x).mean = (∑ i, (p i).weight * Ranked.rk (x i)) / A.b.rank := by
  rw [BS.mean, out, Score.nmean]
  dsimp only
  rw [v.paste_mean A.neutral,
    show Ranked.rk (⊤ : (paste p A.b x).rep.Cut) = A.b.rank from Sb.rk_top _]

variable {D : R.Bundle} {A X : Reg R} (x : ∀ i, (p i).Lat X.b)
    (y : ∀ i, (p i).Lat (A.b.tensor X.b))

private lemma image_hn {a : ℝ} (hd : D.hn = Score.constant a)
    (f : Mor D.gen A.b.gen) (t : ℝ) :
    (f ⊗ₐ aid _).push ((D.tensor (paste p X.b x).rep).hn.ge (t+a)) =
      f.range.tensor ((v.out X x).s.ge t) := by
  rw [Bundle.hn_tensor, hd, Score.tensor,
    IndepPair.tensor_constant_left, Score.ge_addConst, add_sub_cancel_right]
  change (f ⊗ₐ aid _).push ((tLeft D.gen).sub ((v.out X x).s.ge t)) = _
  rw [← Sb.top_tensor, Sb.push_tensor, Mor.push_top, Mor.aid_push]

lemma focus {a : ℝ} (hd : D.hn = Score.constant a)
    {f : Mor D.gen A.b.gen} (hf : D.Integral A.b f) (s : ℝ)
    (hk : ∀ i,
      ((0 : (p i).Lat D).tensor (x i)).form.Integral
        ((y i).form.shift (p i) s) (f ⊗ₐ aid _))
    (t : ℝ) :
    f.range.tensor ((v.out X x).s.ge t) ≤
        (v.out (A ⊗ᵣ X) y).s.ge (t+a-s) ∧
    ((∀ i, y i ≤ (p i).scalarLat _ 1) →
      Credit (A.b.tensor X.b) (t+a-s-1) (f.range.tensor ((v.out X x).s.ge t))) := by
  have b : (D.tensor (paste p X.b x).rep).Budget (paste p _ y).rep
      (f ⊗ₐ aid _) (fare p s) := by
    rw [Bundle.budget_form_iff, ← Bundle.tensor_form, Form.form_rep, Form.form_rep,
      ← v.paste_zero D, ← v.paste_tensor]
    exact v.budget _ (hf.tensor X.b.integral_aid) hk
  rw [← v.image_hn x hd]
  have inc := b.hn (t+a)
  rw [v.fare_deg] at inc
  refine ⟨inc, fun h => ?_⟩
  have k := Credit.of_hn (b.seq (v.upper _ h)) (t+a)
  rwa [Mor.seq_aid, Twist.deg_add, v.fare_deg, v.fare_deg, ← sub_sub] at k

end Venue
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
