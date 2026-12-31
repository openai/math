module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Vertical
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Combining the omitted and modified factors

Part of the proof of `AnalyticUpper`. We work with `full D`, with all original
factors and without exponential normalization. This is generally meromorphic.
`Q S D` is the product of the local **inverse** L-factors over `S`.

If the modified product has no pole, then `D` is `Good`: the continuation exists;
`full D * Q S D` is entire, and `D.L * Q S D` has polynomial vertical growth.
We also record inequalities reading off functional equations. All these manipulations
are for one Euler product at a time.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

noncomputable section

open _root_.NumberField EulerData Filter Set

variable {F : Type} [Field F] [NumberField F]

open scoped ComplexConjugate

def full (D : EulerData F) : MerUnits := D.archFactor * D.L

def Q (S : Finset (FinPlace F)) (D : EulerData F) : MerUnits :=
  ∏ v ∈ S, (D.localFinite v)⁻¹

structure Good (S : Finset (FinPlace F)) (D : EulerData F) : Prop where
  cont : D.HasContinuation
  entire (s) : 0 ≤ (full D * Q S D).ord s
  vertical : Mer.IsVerticalPoly ↑(D.L * Q S D)

variable {D E : EulerData F} {S : Finset (FinPlace F)} {B : ℕ}

lemma full_bar (h : D.HasContinuation) : full D.bar = (full D).conjugate := by
  simp [full, archFactor_bar, h.L_bar]

lemma full_norm (D : EulerData F) (s : ℂ) :
    ‖full D s‖ = ‖D.completed s‖ * D.conductor ^ (-s.re / 2) := by
  have he : full D = D.completed / D.conductorFactor := by
    simp [full, completed, mul_assoc]
  rw [he, MerUnits.div_apply _ (D.conductorFactor_ne_zero s),
    norm_div, norm_conductorFactor, neg_div, Real.rpow_neg D.conductor_pos.le, div_eq_mul_inv]

lemma full_reg (h : ¬ HasPole E) (s : ℂ) : 0 ≤ (full E).ord s := by
  have : 0 ≤ E.completed.ord s := le_of_not_gt fun hn => h ⟨s, hn⟩
  simpa [ord_completed, full]

section

variable (S D)

lemma Q_bar : Q S D.bar = (Q S D).conjugate := by simp [Q, localFinite_bar]

lemma Q_reg (s : ℂ) : 0 ≤ (Q S D).ord s := by
  rw [Q, MerUnits.ord_prod]
  exact Finset.sum_nonneg fun v _ => by
    simpa using D.ord_localFinite_nonpos s v

lemma Q_apply (s : ℂ) : Q S D s = ∏ v ∈ S, (D.localFinite v)⁻¹ s :=
  MerUnits.prod_apply fun v _ => by simpa using D.ord_localFinite_nonpos s v

lemma Q_vertical : Mer.IsVerticalPoly (Q S D) := by
  rw [Q, map_prod]
  exact .prod fun v _ => vp_inv_roots v.one_lt_q _

end

lemma Good.bar (h : Good S D) : Good S D.bar where
  cont := h.cont.bar
  entire s := by rw [full_bar h.cont, Q_bar, ← map_mul, MerUnits.ord_conjugate]; exact h.entire _
  vertical := by rw [h.cont.L_bar, Q_bar, ← map_mul]; exact h.vertical.conjugate

namespace IsModification
variable (h : IsModification S B D E)
include h

lemma roots_omit_eq : (E.omit S).roots = (D.omit S).roots := by
  funext v
  by_cases hv : v ∈ S
  · simp [roots_omit, hv]
  · simp [roots_omit, hv, h.outside v hv]

lemma cont : D.HasContinuation :=
  ((h.continuation.omit S).congr_roots h.roots_omit_eq).of_omit S

lemma finite_eq : D.L * Q S D = E.L * Q S E := by
  simpa [h.continuation.L_omit, h.cont.L_omit, div_eq_mul_inv, Q] using
    ((h.continuation.omit S).L_eq_of_roots h.roots_omit_eq).symm

lemma full_eq : full D * Q S D = full E * Q S E := by
  simp [full, mul_assoc, h.finite_eq, archFactor, shifts, h.arch]

lemma good (hp : ¬ HasPole E) : Good S D where
  cont := h.cont
  entire s := by
    rw [h.full_eq, MerUnits.ord_mul]
    exact add_nonneg (full_reg hp s) (Q_reg ..)
  vertical := by
    rw [h.finite_eq, map_mul]
    exact (h.vertical hp).mul (Q_vertical _ _)

lemma norm_mul (hp : ¬ HasPole E) {s : ℂ} (hQ : Q S D s ≠ 0) :
    ‖full D s‖ * ‖Q S D s‖ = ‖full E s‖ * ‖Q S E s‖ := by
  rw [← _root_.norm_mul, ← MerUnits.mul_apply_right _ hQ, h.full_eq,
    MerUnits.mul_apply (full_reg hp _) (Q_reg ..), _root_.norm_mul]

lemma full_reflect (hp : ¬ HasPole E) (s : ℂ) :
    ‖full E s‖ = ‖full E (1 - conj s)‖ * E.conductor ^ ((1 : ℝ) / 2 - s.re) := by
  rw [full_norm, full_norm, h.reflect hp s, mul_assoc, ← Real.rpow_add E.conductor_pos]
  congr 2
  simp
  ring

lemma compare (hp : ¬ HasPole E) {s : ℂ} {c d : ℝ} (hc : 0 ≤ c)
    (hQ : 0 < ‖Q S D (1 - conj s)‖)
    (hQ' : ‖Q S D (1 - conj s)‖ ≤ ‖Q S D s‖)
    (hQe : ‖Q S E s‖ ≤ c * ‖Q S E (1 - conj s)‖)
    (hr : E.conductor ^ ((1 : ℝ) / 2 - s.re) ≤ d * D.conductor ^ ((1 : ℝ) / 2 - s.re)) :
    0 ≤ (full D).ord s ∧ 0 ≤ (full D.bar).ord (1 - s) ∧
    ‖full D s‖ ≤ c * d * ‖full D.bar (1 - s)‖ * D.conductor ^ ((1 : ℝ) / 2 - s.re) := by
  have reg {z : ℂ} (hz : 0 < ‖Q S D z‖) : 0 ≤ (full D).ord z := by
    simpa [(MerUnits.ord_eq_zero_iff ..).mpr (norm_pos_iff.mp hz)] using (h.good hp).entire z
  rw [full_bar h.cont, MerUnits.ord_conjugate, MerUnits.conjugate_apply, map_sub, map_one,
    Complex.norm_conj]
  have hQs := hQ.trans_le hQ'

  refine ⟨reg hQs, reg hQ, le_of_mul_le_mul_right ?_ hQ⟩
  let r := (1 : ℝ) / 2 - s.re
  let z := 1 - conj s
  calc
    _ ≤ ‖full D s‖ * ‖Q S D s‖ := by gcongr
    _ = ‖full E z‖ * E.conductor ^ r * ‖Q S E s‖ := by
      rw [h.norm_mul hp (norm_pos_iff.mp hQs), h.full_reflect hp s]
    _ ≤ ‖full E z‖ * (d * D.conductor ^ r) * (c * ‖Q S E z‖) :=
      mul_le_mul_of_nonneg
        (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) hQe
        (by have := E.conductor_pos; positivity) (by positivity)
    _ = c * d * D.conductor ^ r * (‖full E z‖ * ‖Q S E z‖) := by ring
    _ = _ := by rw [← h.norm_mul hp (norm_pos_iff.mp hQ)]; unfold r; ring

end IsModification

end
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
