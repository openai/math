module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.ModifiedFactors
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Uniform reflection estimate

In `AnalyticUpper`, this is the estimate for each individual original L-product.
The degree bound is needed only for modified factors. On the original side
we have instead a favorable direction root by root, by modulus one.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

noncomputable section

open _root_.NumberField EulerData Filter Set

variable {F : Type} [Field F] [NumberField F]

open scoped ComplexConjugate

private lemma roots_compare {q : ℕ} (hq : 1 < q) {R : Multiset ℂ} {s t : ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ R,
      ‖1 - a * (q : ℂ) ^ (-s)‖ ≤ c * ‖1 - a * (q : ℂ) ^ (-t)‖) :
    ‖(MerUnits.ofRoots q R)⁻¹ s‖ ≤ c ^ R.card * ‖(MerUnits.ofRoots q R)⁻¹ t‖ := by
  simp only [MerUnits.inv_apply, MerUnits.ofRoots_apply hq, inv_inv]
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul]
    rw [pow_succ', mul_mul_mul_comm c]
    exact mul_le_mul h.1 (ih h.2) (by positivity) (by positivity)

variable {D E : EulerData F} {S : Finset (FinPlace F)} {B : ℕ}

lemma OnCircle.bounds (h : OnCircle S D) {s t : ℂ} (hs : s.re ≤ -2) (ht : 0 < t.re) :
    0 < ‖Q S D t‖ ∧ ‖Q S D t‖ ≤ ‖Q S D s‖ := by
  rw [Q_apply, Q_apply, norm_prod, norm_prod]
  constructor
  · refine Finset.prod_pos fun v hv => norm_pos_iff.mpr ?_
    rw [MerUnits.inv_apply]
    apply inv_ne_zero
    apply (MerUnits.ord_eq_zero_iff ..).mp
    refine MerUnits.ord_ofRoots_eq_zero v.one_lt_q fun a ha => ?_
    rw [h v hv a ha]
    exact Real.one_lt_rpow (by exact_mod_cast v.one_lt_q) ht
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
    suffices ∀ a ∈ D.roots v, ‖1 - a * (v.q : ℂ) ^ (-t)‖ ≤ 1 * ‖1 - a * (v.q : ℂ) ^ (-s)‖ by
      simpa [localFinite] using roots_compare v.one_lt_q zero_le_one this
    intro a ha
    have hq : 2 ≤ (v.q : ℝ) := by exact_mod_cast v.one_lt_q
    rw [one_mul, norm_sub_rev _ (a * _ ^ (-s))]
    refine le_trans (norm_sub_le ..) (le_trans ?_ (norm_sub_norm_le ..))
    simp only [norm_one, norm_mul, h v hv a ha, Complex.norm_natCast_cpow_of_pos v.q_pos,
      Complex.neg_re, one_mul]
    have ht' := Real.rpow_le_one_of_one_le_of_nonpos
      (show 1 ≤ (v.q : ℝ) by linarith) (neg_nonpos.mpr ht.le)
    have hs' : (2 : ℝ) ^ (2 : ℝ) ≤ (v.q : ℝ) ^ (-s.re) := by
      refine (Real.rpow_le_rpow (by positivity) hq (by linarith)).trans ?_
      gcongr <;> linarith
    norm_num at hs'
    linarith

private def cost (B : ℕ) (b : ℝ) (v : FinPlace F) : ℝ :=
  2 * (1 + B * (v.q : ℝ) ^ b)

private lemma one_le_cost (B : ℕ) (b : ℝ) (v : FinPlace F) : 1 ≤ cost B b v := by
  unfold cost
  linarith [show 0 ≤ (B : ℝ) * (v.q : ℝ) ^ b from by positivity]

private lemma modified_bounds (h : IsModification S B D E) {b : ℝ} (hb : 0 ≤ b)
    (hB : 2 * (B : ℝ) ≤ 2 ^ b) {s t : ℂ} (hs : -b ≤ s.re) (ht : b ≤ t.re) :
    ‖Q S E s‖ ≤ (∏ v ∈ S, cost B b v ^ B) * ‖Q S E t‖ := by
  rw [Q_apply, Q_apply, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
  have hc := one_le_cost B b v
  refine (roots_compare (R := E.roots v) (t := t) v.one_lt_q (by positivity : 0 ≤ cost B b v)
    ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (h.degree v hv)) (norm_nonneg _))
  intro a ha
  have hq : 2 ≤ (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have ha' := h.roots v hv a ha
  have h1 : 1 / 2 ≤ ‖1 - a * (v.q : ℂ) ^ (-t)‖ := by
    refine le_trans ?_ (norm_sub_norm_le ..)
    rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos v.q_pos, Complex.neg_re,
      Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_sub_comm, div_le_iff₀ (by
        have := v.q_pos; positivity)]
    have : (2 : ℝ) ^ b ≤ (v.q : ℝ) ^ t.re := by
      refine (Real.rpow_le_rpow (by positivity) hq (by linarith)).trans ?_
      gcongr; linarith
    linarith
  refine le_trans (norm_sub_le ..) (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by linarith)))
  rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos v.q_pos, Complex.neg_re,
    cost, mul_comm 2, mul_assoc _ (2 : ℝ)]
  norm_num
  gcongr <;> linarith

/-- Regularity and comparison far from the critical line. -/
def Far (D : EulerData F) (b c : ℝ) : Prop :=
  ∀ s : ℂ, -b ≤ s.re → s.re ≤ 1 - b →
    0 ≤ (full D).ord s ∧ 0 ≤ (full D.bar).ord (1 - s) ∧
    ‖full D s‖ ≤ c * ‖full D.bar (1 - s)‖ * D.conductor ^ ((1 : ℝ) / 2 - s.re)

lemma eventually_far (S : Finset (FinPlace F)) (B : ℕ) :
    ∀ᶠ b in atTop, ∃ c, 1 ≤ c ∧ ∀ D E : EulerData F, OnCircle S D →
      IsModification S B D E → ¬ HasPole E → Far D b c := by
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).eventually (eventually_ge_atTop
      (2 * (B : ℝ)))] with b hb hB
  let c := ∏ v ∈ S, cost B b v ^ B
  have hc : 1 ≤ c := Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (one_le_cost ..)
  have hb' : (1 : ℝ) ≤ B + 1 := by simp
  refine ⟨c * ((B : ℝ) + 1) ^ (b + 1),
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hb' (by linarith)), ?_⟩
  intro D E hD h hp s hs hs'
  have ht : b ≤ (1 - conj s).re := by simp; linarith
  obtain ⟨h1, h2⟩ := hD.bounds (s := s) (t := 1 - conj s) (by linarith) (by linarith)
  refine h.compare hp (c := c) (by linarith) h1 h2 (modified_bounds h (by linarith)
    hB hs ht) ?_
  have ed := E.conductor_pos
  have dd := D.conductor_pos
  rw [← div_le_iff₀ (by positivity), ← Real.div_rpow ed.le dd.le]
  refine le_trans (Real.rpow_le_rpow (by positivity) (show E.conductor / D.conductor ≤
    (B : ℝ) + 1 by linarith [h.ratio]) (by linarith)) ?_
  gcongr
  linarith

end
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
