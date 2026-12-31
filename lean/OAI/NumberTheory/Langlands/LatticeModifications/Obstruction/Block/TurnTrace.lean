module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Profit

/-!
# Trace bound for working blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

namespace Block

open CategoryTheory.Langlands
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {J L I : Type} [Fintype J] [Fintype I]
variable {X : Block W f I} {B : Book M J L} {q : Params} [TensorExact C]

lemma Fair.plan_range {d : I → M → ℝ}
    (hq : q.Valid) (h : X.Fair d q.R) (hs : Fintype.card I ≤ q.R ^ 2)
    {F} (hf : Score.InRange F (-q.R) q.R) :
    (plan (X.price d q.R) F).InRange (-q.span) q.span ∧
    ∀ t, X.barrier (q.R^8) ((plan (X.price d q.R) F).ge t) = 0 := by
  have hc : Fintype.card I * q.R + q.R ≤ q.span := by
    unfold Params.span
    have z : q.R ≤ q.R^3 := le_self_pow₀ hq.R_one (by decide)
    linarith only [z,hq.R_pos, mul_le_mul_of_nonneg_right hs hq.R_pos.le,
      mul_le_mul_of_nonneg_right hq.R_ge (pow_nonneg hq.R_pos.le 3)]
  have r := (h.regular.tilted hq.R_pos.le hf).mono hc
  have e : ∀ x, tilt (X.price d q.R) F x = X.barrier (q.R^8) x +
      tilt (X.fees d q.R) F x := fun _ => add_assoc ..
  refine ⟨h.barrier.slope_range r e, h.barrier.supports r e ?_⟩
  unfold Params.span
  rw [show 8=4+4 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by linarith only [hq.R_ge] : 4 ≤ q.R) (le_self_pow₀ hq.R_one (by decide)))
    hq.span_pos.le

namespace Works

open Finset
open scoped BigOperators

variable [DecidableEq J]
variable {F : Score (Sb X.out)}

/-- Average optimal energy at a corner movement is at most the baseline + 1. -/
theorem trace (h : X.Works B q) (s : I → Dial L)
    (hs : Fintype.card I ≤ q.R ^ 2) (hf : F.InRange (-q.R) q.R) :
    (𝔼 ξ, best (X.turn B q s (corner ξ)) F) ≤ best (X.base B q) F + 1 := by
  rcases (rk_nonneg (⊤ : Sb X.out)).eq_or_lt with z|hp
  · simp [best,earn_of_zero z.symm]
  let e : Encoder B q X := {
    lab := h.toRegime
    small := hs
    offset := fun x => bonus F x + X.barrier (q.R^8) x
    cap := q.R + q.R^8
    admissible := (regular_bonus h.valid.R_pos.le hf).add h.rest.barrier.regular
    dial := s
    good := fun hx => h.spin s hx
  }
  set N := rk (⊤ : Sb X.out)
  have f (x) (hx : InCube x) : e.bill x =
      N * (best (X.turn B q s x) F + F.nd2 0 ^ 2/2 + q.span^2/2)
      + q.span * (X.turn B q s x ⊤ + bonus F ⊤) := by
    have o : e.objective x = tilt (X.turn B q s x) F := by
      funext y
      rw [tilt, turn, price, add_comm _ (bonus F y), ← add_assoc]
      rfl
    have k := h.spin s hx
    rw [Encoder.bill, Encoder.profit, o]
    exact k.priceReg.integral_tilt hf.bounded (k.plan_range h.valid hs hf).1
      (neg_le_self h.valid.span_pos.le)
  have z := e.trace hp
  rw [expect_congr rfl (fun ξ _ => f _ (corner_inCube ξ)), f 0 zero_inCube,
    X.turn_zero] at z
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at z
  apply le_of_mul_le_mul_left _ hp
  change N * _ ≤ N * _
  linarith only [z, mul_le_mul_of_nonneg_left (h.top_corner s) h.valid.span_pos.le]

end Works

/-- Spectator fluctuation in the comparison argument.
Here `d` is the base rates; `g` the moved rates. -/
def surprise (X : Block W f I) (d g : I → M → ℝ) (R : ℝ) (F : Score (Sb X.out)) :=
  2 * best (X.price g R) F -
    earn (X.price g R) F (plan (X.price d R) F) -
    best (X.price d R) F

open Finset
open scoped BigOperators

lemma Works.surprise [DecidableEq J] {F : Score (Sb X.out)}
    (h : X.Works B q) (s : I → Dial L)
    (hs : Fintype.card I ≤ q.R ^ 2) (hf : F.InRange (-q.R) q.R) :
    (𝔼 ξ, X.surprise (B.resting q) (B.rates q s (corner ξ)) q.R F) ≤ 2 := by
  change (𝔼 ξ, (2 * best (X.turn B q s (corner ξ)) F -
    earn (X.turn B q s (corner ξ)) F (plan (X.base B q) F) -
    best (X.base B q) F)) ≤ _
  have a : (plan (X.base B q) F).Bounded := h.rest.priceReg.bounded_plan hf.bounded
  have e := h.earn_corner s F a.l2.l1
  change best (X.base B q) F ≤ _ at e
  rw [expect_sub_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  linarith only [e,h.trace s hs hf]

end Block
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
