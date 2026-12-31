module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Spangle
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Cadence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SetupFlag
public import OAI.NumberTheory.Langlands.FlagNeutral
import OAI.NumberTheory.Langlands.LMS.Solar.SunBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! # Level cuts whose cost cancels after bracing -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open Combinatorics.Langlands

open ArithmeticIntersections Arith GaloisReciprocity

open EN

variable {R : Arith} [HaveSun] [R.Full] [R.FormComplete]
  [LMS.JTheory.{0}]
  {p : Bool → R.Place} (hp : Distinct p) (unit : ∀ i, (p i).weight = 1)
  (th : (R.setup p).StrongTheory)
  {l : ∀ i, Halo (p i)} (glow : ∀ i, Glow (p i).canSun (l i))

omit [R.FormComplete] in
include glow in
private theorem J_value (A : Row R.B) (one : A.dim = 1)
    (z : (R.setup p).Refs clef A) (u : A.bdl.Cut) :
    lossSum ((R.setup p).sunMap A) clef z (A.ofScore (.ind u)) =
      ∑ i, (l i).value A u (z i) := by
  unfold lossSum
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [glow, one]
  exact congrArg (fun x => 1 * x) ((p i).canSun.sunMap_J _ _)

include hp unit th glow

/-- In the brace of a cost-nonnegative problem on a unit neutral row,
all degrees are nonpositive, top has degree zero, and all levels of any
cost-zero solution have degree zero. -/
theorem taut [FlagLayerTheorem.{0}]
    (A : Row R.B) (ne : A.bdl.Neutral) (one : A.dim = 1)
    (z : (R.setup p).Refs clef A)
    (nn : ∀ x, 0 ≤ (R.setup p).cost clef z x)
    (y) (zero : (R.setup p).cost clef z y = 0) :
    (∀ u, (brace p A z).d u ≤ 0) ∧
      (brace p A z).d ⊤ = 0 ∧
      ∀ t, (brace p A z).d ((A.toScore y).ge t) = 0 := by
  obtain ⟨e, he⟩ := setup_flag th ne (clef_valid _ unit) z
  have neg (x) : e x ≤ 0 := by
    rw [← A.toScore_ofScore x, he]
    rw [← EReal.neg_le_neg_iff, neg_zero, neg_neg]
    exact nn _
  have eq (u) : (brace p A z).d u = e (.ind u) := by
    rw [← A.toScore_ofScore (.ind u), he]
    unfold LMS.ArithSetup.cost augCost
    rw [J_value glow A one z]
    rw [hp.stitch (fun i => (glow i).stitches (unit i))]
    change _ = -(R.rowCost _ - _)
    unfold rowCost Degree.cost
    rw [A.toScore_ofScore, one]
    change _ = -(_ * -A.bdl.degree.lovasz (.ind u) - _)
    rw [Degree.lovasz_ind, Bundle.degree_apply, inv_one, EReal.coe_one, one_mul,
      EReal.neg_sub (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)), neg_neg]

  refine ⟨fun u => (eq u).trans_le (neg _), ?_, ?_⟩
  · have h := (e.eq_zero_iff neg 0).mp e.zero 0
    rw [eq]
    change e (.ind ((Score.constant 0).ge 0)) = 0 at h
    simpa only [Score.ge_constant, le_refl, ite_true] using h
  intro t
  rw [eq]
  exact (e.eq_zero_iff neg _).mp (by rw [he, zero, neg_zero]) t

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
