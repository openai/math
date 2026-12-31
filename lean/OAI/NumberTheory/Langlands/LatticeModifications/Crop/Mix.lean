module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Playbill
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Probability.Langlands.CallConvolution

/-!
# Tensor preservation of thinness and precision

Shield records the context bound and the charge fraction in a
single width. The tensor rules keep that width. Display sensitivity
charges only on the active tail of its context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Combinatorics.Langlands Geometry.Langlands Probability.Langlands

open MeasureTheory Set

structure Shield (R a r : ℝ) (μ : Measure ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  le : ∀ᵐ t ∂μ, t ≤ a
  tail : μ.real (Ioi (a-R)) ≤ r

variable {R a b r p : ℝ} {μ ν : Measure ℝ}

lemma Shield.nonneg (h : Shield R a r μ) : 0 ≤ r := measureReal_nonneg.trans h.tail

lemma Shield.conv (h : Shield R a r μ) (k : Shield R b p ν) :
    Shield R (a+b) (r*p) (μ ∗ ν) := by
  have := h.probability
  have := k.probability
  have v : ∀ᵐ t ∂(μ.prod ν), t.1 ≤ a ∧ t.2 ≤ b :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν) |>.ae h.le).and
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν) |>.ae k.le)
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.conv, ae_map_iff measurable_add.aemeasurable measurableSet_Iic]
    exact v.mono fun _ ht => add_le_add ht.1 ht.2
  · refine le_trans ?_ (mul_le_mul h.tail k.tail measureReal_nonneg h.nonneg)
    rw [Measure.conv]
    simp only [Measure.real]
    rw [Measure.map_apply measurable_add measurableSet_Ioi, ← ENNReal.toReal_mul, ← Measure.prod_prod]

    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [v] with t ht using fun (h' : _ < t.1+t.2) =>
      ⟨show _ < t.1 by linarith only [h',ht.2], show _ < t.2 by linarith only [h',ht.1]⟩

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {o : S A} {x : S A} {s : S B} {y : S B}

lemma dis_prob (o x : S A) : IsProbabilityMeasure (displacement o x) :=
  ⟨by
    have h := displacement_univ o x
    rw [S.mass, Measure.real] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top (displacement o x) univ), h, ENNReal.ofReal_one]⟩

lemma Thin.shield (h : Thin R r o x) : Shield R 0 r (displacement o x) where
  probability := dis_prob ..
  le := (ae_displacement_le ..).mpr (by simpa using h.le)
  tail := by simpa using h.tail

lemma Thin.mul (c : S.Convolution) (h : Thin R r o x) (k : Thin R p s y) :
    Thin R (r*p) (S.mul o s) (S.mul x y) where
  le := S.mul_mono h.le k.le
  tail := by rw [c]; simpa using (h.shield.conv k.shield).tail


lemma Thin.act (h : Thin R r o x) (i : A.Iso B) :
    Thin R r (S.act i o) (S.act i x) := by
  refine ⟨S.act_mono _ h.le, ?_⟩
  have : displacement (S.act i o) (S.act i x) = displacement o x :=
    displacement_eq _ _ (integrable_displacement ..) fun _ => by
      rw [callPayoff_displacement, ← S.act_shift, S.gap_act]
  rw [this]; exact h.tail

def Playbill.mul (x : Playbill (S A)) (y : Playbill (S B)) : Playbill (S (A*B)) :=
  ⟨S.mul x.display y.display, x.fee + y.fee⟩

def Playbill.act (i : A.Iso B) (x : Playbill (S A)) : Playbill (S B) :=
  ⟨S.act i x.display, x.fee⟩

variable {X X' : Playbill (S A)} {Y Y' : Playbill (S B)} {e d : ℝ}

lemma Close.act (h : Close R r e o X X') (i : A.Iso B) :
    Close R r e (S.act i o) (X.act i) (X'.act i) := by
  refine ⟨?_, ?_, h.fee⟩
  all_goals simp only [Playbill.act, ← S.act_shift, ← S.act_sup, S.gap_act]
  · exact h.forward
  · exact h.backward

lemma Thin.contract (c : S.Convolution) (hy : Thin R p s y)
    (hx : x ≤ o) (x' : S A) :
    gap (S.mul x y) (S.mul x' y ⊔ shift (S.mul o s) (-R)) ≤
      p * gap x (x' ⊔ shift o (-R)) := by
  rw [eq_sub_of_add_eq (gap_chain ..).symm, ← S.mul_sup_left,
    ← callPayoff_displacement, ← callPayoff_displacement, c, c]
  have i (x : S A) := integrable_callPayoff_sub (integrable_displacement o x)
    (integrable_displacement s y) (-R)
  rw [callPayoff_conv (integrable_displacement ..) (integrable_displacement ..),
      callPayoff_conv (integrable_displacement ..) (integrable_displacement ..),
      ← integral_sub (i _) (i _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy.tail (gap_nonneg ..))
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_Ioi]
  refine integral_mono_ae ((i _).sub (i _)) ((integrable_const _).indicator measurableSet_Ioi) ?_
  filter_upwards [hy.shield.le] with z hz
  simp only [callPayoff_displacement, gap_chain, add_sub_cancel_right]
  by_cases h : z ∈ Ioi (-R)
  · rw [indicator_of_mem h]
    exact gap_anti_right (sup_le_sup le_rfl (shift_mono le_rfl (by linarith))) _
  · rw [indicator_of_notMem h]
    exact gap_nonpos.mpr (hx.trans ((le_shift o
      (sub_nonneg.mpr (not_lt.mp h))).trans le_sup_right))

lemma Close.mul_right (c : S.Convolution)
    (h : Close R r e o X X')
    (hx : X.display ≤ o) (hx' : X'.display ≤ o) (hy : Thin R p s Y.display) :
    Close R (r*p) e (S.mul o s) (X.mul Y) (X'.mul Y) := by
  refine ⟨(hy.contract c hx _).trans ?_, (hy.contract c hx' _).trans ?_, ?_⟩
  · rw [mul_comm r p, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.forward hy.nonneg
  · rw [mul_comm r p, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.backward hy.nonneg
  · simpa [Playbill.mul] using h.fee

lemma Playbill.mul_comm (X : Playbill (S A)) (Y : Playbill (S B)) :
    (X.mul Y).act (.mulComm ..) = Y.mul X := by
  simp [mul, act, S.act_mulComm, add_comm]

lemma Close.mul (c : S.Convolution)
    (h : Close R r e o X X') (k : Close R p d s Y Y')
    (hx : Thin R r o X.display) (hx' : Thin R r o X'.display)
    (hy : Thin R p s Y.display) (hy' : Thin R p s Y'.display) :
    Close R (r*p) (e+d) (S.mul o s) (X.mul Y) (X'.mul Y') := by
  refine (h.mul_right c hx.le hx'.le hy).trans ?_
  rw [mul_comm]
  have i := (k.mul_right c hy.le hy'.le hx').act (.mulComm ..)
  rwa [S.act_mulComm, Playbill.mul_comm, Playbill.mul_comm] at i

lemma Thin.refl (R : ℝ) (o : S A) : Thin R 1 o o :=
  ⟨le_rfl, (measureReal_mono (subset_univ _)).trans (by simp [displacement_univ])⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
