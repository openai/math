module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Priced.Price
public import OAI.NumberTheory.Langlands.PriceArchAPI

/-!
# Tariff of priced slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price
open scoped NNReal

variable {R : Arith} {K : GField} {L : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma intercept_mc (h : ArchPrice K) (I : FBand L) :
    ∃ Q : K.G → K.G → ℝ, ∀ a : K.G → ℝ, 0 ≤ a →
      intercept K (coat I a) = ∑ i, ∑ j, a i * a j * Q i j := by
  obtain ⟨Q, _, hq⟩ := h.quadratic (fun β => stamp I β 1)
    (fun _ => (stamp_step ..).trackGood)
  refine ⟨Q, fun a ha => ?_⟩
  specialize hq (fun i => ⟨a i, ha i⟩)
  simp_rw [smul_stamp_one] at hq
  exact hq

lemma intercept_stamp (h : ArchPrice K) (I : FBand L) (hI : I.len ≤ Real.log 2)
    (β : K.G) {a : ℝ} (ha : 0 ≤ a) :
    intercept K (stamp I β a) = (stamp I β a).moment * a * bandRate K I.len := by
  have hc := h.band I.lo I.len a β I.len_pos hI ha
  rw [show I.lo + I.len = I.hi from add_sub_cancel ..] at hc
  exact hc

variable {X : R.Bundle} {r w : ℝ} {P : Profile K.G → X.Cut}

lemma bill_formula (hp : Priced K X r w P) (hn : X.Neutral)
    {f : Profile K.G} (hs : f.Step) (hw : f.mass < w) :
    X.height (P f) ≠ ⊤ ∧
      (X.height (P f)).toReal = r * (w * f.moment + intercept K f) := by
  have e := (hn.coe_height (P f)).trans (hp.affine f hs hw)
  generalize (r * (w * f.moment + intercept K f)) = c at *
  constructor
  · intro h; simp [h] at e
  · simpa using congrArg EReal.toReal e

theorem tariff (hp : Priced K X r w P) (hn : X.Neutral) (h : ArchPrice K) :
    Tariff X r w P where
  finite I a hw := (bill_formula hp hn (coat_step I a) hw).1
  matrix I c hw := by
    obtain ⟨Q, hQ⟩ := intercept_mc h I
    refine ⟨fun i j => r * Q i j, fun x hx => ?_⟩
    have hm := (Profile.mass_le_mass (coat_le_coat le_rfl hx.2)).trans_lt hw
    rw [bill, (bill_formula hp hn (coat_step I x) hm).2, hQ x hx.1,
      coat_moment_of_nonneg I hx.1, mc, mul_add]
    congr 1
    · ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  single I hI β _ ha hw := by
    rw [(bill_formula hp hn (stamp_step I β _) hw).2,
      intercept_stamp h I hI β ha, stamp_moment, max_eq_left ha]
    ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
