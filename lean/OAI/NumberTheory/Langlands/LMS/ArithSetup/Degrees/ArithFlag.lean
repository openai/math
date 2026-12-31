module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithStrong
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.FlagDegree
import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithDegrees
import OAI.NumberTheory.Langlands.EN.AugCost

/-!
# Signed costs as flag degrees

Given a suitable chart between the arithmetic cone and a score space, the
negative adjusted cost defines a flag degree there. No scaling to total
units: only the rank-one case is used to compare optimizers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ArithSetup
open EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type}

variable {D : ArithSetup C V} {A : Row C} {s : RefSpec V}
  {S : Type} [CompleteLattice S] [Ranked S] [CutOK S]

theorem Degrees.flag [JTheory.{0}] (h : D.Degrees A)
    (f : D.G A ≃o Score2 S) (h0 : f 0 = 0)
    (hshift : ∀ x t, f (shift x t) = (f x).addConst t)
    (hdil : ∀ x t, f (dilate t x) = (f x).scale t)
    (hc : Continuous f.symm)
    (hs : s.Valid D.wt) (z : D.Refs s A) :
    ∃ e : FlagDegree S, ∀ x, e (f x) = -D.cost s z x := by
  let := h.cone
  have hcost : GoodCost (D.cost s z) := h.good.goodCost_aug hs z
  let e : FlagDegree S := {
    toFun x := -D.cost s z (f.symm x)
    total := ∑ i, s.w i * rk (z i)
    zero := by rw [← h0, f.symm_apply_apply, hcost.zero, neg_zero]
    ne_top x := by simpa using hcost.ne_bot (f.symm x)
    usc := by
      intro x b hb
      have neg (a : EReal) : -a < b ↔ -b < a := by rw [← EReal.neg_lt_neg_iff, neg_neg]
      exact ((hcost.lsc.comp hc) x _ ((neg _).mp hb)).mono (fun _ => (neg _).mpr)

    supermod x y := by
      simp only [map_sup, map_inf]
      exact h.supermod hs z _ _
    addConst x t := by
      obtain ⟨x,rfl⟩ := f.surjective x
      rw [← hshift, f.symm_apply_apply, f.symm_apply_apply, h.cost_shift]
      exact EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    scale x r hr := by
      obtain ⟨x,rfl⟩ := f.surjective x
      rw [← hdil, f.symm_apply_apply, f.symm_apply_apply, hcost.dilate_eq x hr, mul_neg] }
  refine ⟨e, fun x => ?_⟩
  change -D.cost s z (f.symm (f x)) = _
  rw [f.symm_apply_apply]

end OAI.NumberTheory.Langlands.LMS.ArithSetup
