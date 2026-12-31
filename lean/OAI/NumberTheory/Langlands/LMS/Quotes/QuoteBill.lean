module

public import OAI.NumberTheory.Langlands.LMS.Section
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# The quote test, in total units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {G : LMS C} {A B : Row C}

namespace Quotes

open Langlands

variable {I : Type*} {L : I → LMS C} (n : I → ℝ) (R : ∀ i, G.Solar (L i)) (p : G.Section)
  (s : Finset I)

def bill (x m : G A) : ℝ :=
  A.dim * (pairing x (p A) - pairing x (coneAdd (p A) (dilate (∑ i ∈ s, n i) m)) +
    ∑ i ∈ s, n i * (R i).J x (R i m))

private theorem sum_pair (h : A.Same B) (x x' : G A) (y y' : G B) :
    h.sum.dim * pairing (G.sum h x y) (G.sum h x' y') =
      A.dim * pairing x x' + B.dim * pairing y y' := by
  unfold pairing
  rw [← G.sum_zero_zero h, ← mul_div_assoc, mul_sub, mul_add, G.dist_sum_sq, G.dist_sum_sq,
    G.dist_sum_sq]
  ring

variable [G.Cone] [JTheory.{u}]

theorem bill_act (e : A.Iso B) (x m : G A) :
    bill n R p s (G.act e x) (G.act e m) = bill n R p s x m := by
  unfold bill
  have hi := G.isometry_act e
  rw [← p.act e, ← hi.dilate (G.act_zero e), ← hi.coneAdd (G.act_zero e),
    hi.pairing (G.act_zero e), hi.pairing (G.act_zero e), ← e.dim_eq]
  simp only [Solar.map_act, fun i => (R i).laws.J_act e x (R i m)]

theorem bill_sum (h : A.Same B) (x m : G A) (y k : G B) :
    bill n R p s (G.sum h x y) (G.sum h m k) = bill n R p s x m + bill n R p s y k := by
  have eJ : h.sum.dim * (∑ i ∈ s, n i * (R i).J (G.sum h x y) (R i (G.sum h m k))) =
      A.dim * (∑ i ∈ s, n i * (R i).J x (R i m)) + B.dim * ∑ i ∈ s, n i * (R i).J y (R i k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm _ (n i), (R i).map_sum, (R i).laws.J_sum]
    ring
  unfold bill coneAdd
  rw [p.sum, ← G.sum_dilate, ← G.sum_interp, ← G.sum_dilate, mul_add, mul_sub,
    sum_pair, sum_pair, eJ]
  ring

end Quotes
end OAI.NumberTheory.Langlands.LMS
