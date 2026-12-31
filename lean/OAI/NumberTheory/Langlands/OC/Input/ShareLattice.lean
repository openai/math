module

public import OAI.NumberTheory.Langlands.OC.Input.Balance
import OAI.NumberTheory.Langlands.OC.BudgetSplit
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-!
# Sharing commutes with lattice operations

We follow SP's splitting argument, in a version computing intersections
first and then sums by degree. To test a lower bound against the putative
intersection, we apply to it both the identity and the clearing scalar
of a large measured shift. Additive splitting yields a budget for
both. Meridian then allows subtracting the shift from this budget for the
clearing scalar, which gives precisely the required inclusion.
This avoids making the jointly epic row explicit; instead it uses
the domain computation directly.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Input

open Arith Divisor

variable {s : Scale} {F : LField} {R : Arith} (d : Input s F R)
variable {A B C A' B' : Syntax} {M N : Mat (A.space s) (B.space s) F} {x y : s.ι → F}
variable {m n : Divisor s F} {L : R.UnitForm}

private lemma test (D : R.Twist) :
    L ≤ D.form ↔ L.rep.Budget R.unit (aid _) D := by
  rw [Form.le_iff, Bundle.budget_form_iff, L.form_rep,
    show D.form +ᵥ R.unit.form = D.form from add_zero D.form]
  rfl

private lemma sharpen {x : Mor (tUnit R.G) (tUnit R.G)} {D E : R.Twist}
    (h : Meridian x E)
    (b : L.rep.Budget R.unit (aid _) D)
    (c : L.rep.Budget R.unit x D) :
    L.rep.Budget R.unit x (E + D) := by
  let K := L.rep.twist (-D)
  have t (y : Mor (tUnit R.G) (tUnit R.G)) (by' : L.rep.Budget R.unit y D) :
      K.form.Integral 0 y := by
    change K.form.Integral R.unit.form y
    rwa [Bundle.integral_form, ← Bundle.budget_zero, Bundle.budget_twist_left,
      zero_sub, neg_neg]
  have r := h.lift ((Form.le_iff ..).mpr (t _ b)) (t _ c)
  have u : K.Budget R.unit x E := by
    rwa [Bundle.budget_form_iff,
      show E.form +ᵥ R.unit.form = E.form from add_zero E.form]
  rwa [Bundle.budget_twist_left, sub_neg_eq_add] at u

variable [AdeleBoxBound] [R.NeutralTensor]

private lemma lower_step (hm : L ≤ (d.share m).form) (hn : L ≤ (d.share n).form)
    (b : Divisor s F) (large : (m ⊔ n).deg ≤ b.deg)
    (hx : (Mat.scalar x).Budget (b - (m ⊓ n))) :
    L.rep.Budget R.unit (d.stamp x) (d.share b) := by
  rw [sub_inf] at hx
  obtain ⟨P,Q,e,hp,hq⟩ := hx.split (by rwa [← sub_sup, deg_sub, sub_nonneg])
  have p := ((test _).mp hm).seq (d.share_budget (A := .unit) (B := .unit) hp)
  have q := ((test _).mp hn).seq (d.share_budget (A := .unit) (B := .unit) hq)
  rw [Mor.aid_seq, share_sub, add_sub_cancel] at p q
  have r := p.add q
  rw [← d.frac_add hp.admissible hq.admissible, e] at r
  exact r

lemma share_lower (hm : L ≤ (d.share m).form) (hn : L ≤ (d.share n).form) :
    L ≤ (d.share (m ⊓ n)).form := by
  let p := m ⊓ n
  let t := ((m ⊔ n).deg - p.deg) / d.place.weight
  have le : p ≤ m ⊔ n := inf_le_left.trans le_sup_left
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (deg_mono le)) d.place.weight_pos.le
  let b := p + d.margin t
  have large : (m ⊔ n).deg ≤ b.deg := by
    unfold b
    rw [deg_add, margin, deg_horizon, pole_deg, mul_div_cancel₀ _ d.place.weight_pos.ne',
      add_sub_cancel]
  obtain ⟨a,ne,h,_,k,_⟩ := d.measured_clear (A := .unit) (B := .unit)
    ht (Mat.budget_zero rfl _)
  have pole_pos : 0 ≤ d.pole t := (single_nonneg _).mpr ht
  have one : (Mat.scalar 1).Budget (d.margin t) :=
    Mat.budget_scalar_one.mono (horizon_nonneg (by
      rw [pole_deg]; exact mul_nonneg d.place.weight_pos.le ht))
  have sub : b - (m ⊓ n) = d.margin t := add_sub_cancel_left ..
  have c := d.lower_step hm hn b large (x := a)
    (by rw [sub]; exact h.mono (sub_le_self _ pole_pos))
  have u := d.lower_step hm hn b large (x := 1) (by rwa [sub])
  rw [d.stamp_one] at u
  have inv := h.admissible.budget_inv
  rw [h.eq (Mat.scalar_ne (.of_forall ne)) (by rw [deg_sub, margin, deg_horizon, sub_self])]
    at inv
  have r := (sharpen k u c).seq (d.stamp_budget inv)
  have e : -d.place.twist t + d.share b + d.share (-(d.margin t - d.pole t)) = d.share p := by
    rw [share_neg, share_sub, share_pole, show b = p + d.margin t from rfl, share_add]
    abel
  rw [e, ← d.stamp_mul h.admissible inv.admissible,
    show a * a⁻¹ = 1 from funext fun i ↦ mul_inv_cancel₀ (ne i), d.stamp_one] at r
  exact (test _).mpr r

lemma share_inf (m n) : IsGLB {(d.share m).form, (d.share n).form} (d.share (m ⊓ n)).form := by
  refine ⟨?_, fun _ h ↦ d.share_lower (h (by simp)) (h (by simp))⟩
  rintro x (rfl|h)
  · exact d.share_mono inf_le_left
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact d.share_mono inf_le_right

theorem share_law : TwistLaw d.share := by
  refine ⟨d.share_add, d.share_mono, d.share_deg, fun m n ↦ ?_⟩
  have l : (d.share m).form ≤ (d.share (m ⊔ n)).form := d.share_mono le_sup_left
  have r : (d.share n).form ≤ (d.share (m ⊔ n)).form := d.share_mono le_sup_right
  obtain ⟨q,hq⟩ := Form.exists_lub l r
  have lo : q ≤ (d.share (m ⊔ n)).form := hq.2 (by simpa using And.intro l r)
  have e := Form.deg_lub_add_deg_glb hq (d.share_inf m n)
  have eq : q = (d.share (m ⊔ n)).form := by
    by_contra ne
    have lt := Form.deg_strictMono (lo.lt_of_ne ne)
    have add : d.share (m ⊔ n) + d.share (m ⊓ n) = d.share m + d.share n := by
      rw [← share_add, ← share_add, add_comm (m ⊔ n), inf_add_sup]
    have a := congrArg Twist.deg add
    rw [Twist.deg_add, Twist.deg_add] at a
    unfold Twist.deg at a
    exact lt.ne (add_right_cancel (e.trans a.symm))
  rwa [← eq]

end Input
end OAI.NumberTheory.Langlands.OC
