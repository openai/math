module

import OAI.NumberTheory.Langlands.TensorSbBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SurTug
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever

/-!
# Listen for a good threshold
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

open MeasureTheory

namespace Dial
variable (d : Dial T G U W) (F : BS W) (p : Leaf T A X) (w : A → G)

def both := ((0 : BS X) ⊗ₛ F) ⊔ d.slide F p w

def interested (t : ℝ) := (d.both F p w).sur t - F.sur t

lemma integral_interested :
    ∫ t, d.interested F p w t = d.throb F p w / 2 := by
  unfold interested both throb slide tug
  rw [integral_sur_diff, d₁_call]
  simp only [BS.call, addConst_zero, mean_mv, mean_tensor, mean_zero, zero_add]
  rw [sup_comm _ (_ ⊗ₛ F)]
  ring

lemma interested_le_one (t) : d.interested F p w t ≤ 1 :=
  (sub_le_self _ (F.sur_nonneg t)).trans (sur_le ..)

lemma interested_tail (h : F.Capped 1) {t} (ht : t ∉ Set.Icc (-1:ℝ) 1) :
    d.interested F p w t ≤ 0 := by
  rw [interested, ← F.sur_zero_tensor X]
  apply sub_nonpos.mpr
  apply nrk_mono
  rw [both, sup_s, Score.ge_sup, sup_le_iff, slide_ge, ge_zero_tensor]
  refine ⟨le_rfl, ?_⟩
  rcases lt_or_ge t (-1) with l|l
  · have e := h.1 t
    rw [Score.ge_constant, ite_eq_left l.le, top_le_iff] at e
    simp [swipe,e]
  · have e := h.2 t
    rw [Score.ge_constant, ite_eq_right (fun k => ht ⟨l,k⟩), le_bot_iff] at e
    simp [swipe,e]

end Dial

namespace Allowance
variable {P Q : ℝ → ℝ → Prop} {a b : ℝ}

lemma add (h : Allowance a P) (k : Allowance b Q) :
    Allowance (a+b) (fun t c => ∃ d e, P t d ∧ Q t e ∧ d ≤ c ∧ e ≤ c) := by
  obtain ⟨f,n,i,t,p⟩ := h
  obtain ⟨g,m,j,u,q⟩ := k
  exact ⟨fun x => f x + g x, fun _ => add_nonneg (n _) (m _), i.add j,
    (integral_add i j).le.trans (add_le_add t u),
    fun x hx => ⟨_,_,p x hx,q x hx,le_add_of_nonneg_right (m _),le_add_of_nonneg_left (n _)⟩⟩

lemma scale (h : Allowance a P) (hb : 0 ≤ b) :
    Allowance (b*a) (fun t c => ∃ d, P t d ∧ b*d = c) := by
  obtain ⟨f,n,i,t,p⟩ := h
  exact ⟨fun x => b*f x, fun _ => mul_nonneg hb (n _), i.const_mul b,
    (integral_const_mul ..).le.trans (mul_le_mul_of_nonneg_left t hb),
    fun x hx => ⟨_,p x hx,rfl⟩⟩

omit [NeutralTensor R] in
lemma thin (F : BS W) (ha : 0 ≤ a) :
    Allowance a (fun t c => c = F.sur t - F.sur (t+a)) := by
  refine ⟨fun t => F.sur t - (F.addConst (-a)).sur t, fun t => ?_, integrable_sur_diff .., ?_,
    fun t _ => ?_⟩
  · dsimp only
    rw [sur_shift]
    exact sub_nonneg.mpr (F.sur_antitone (by linarith))
  · rw [integral_sur_diff, mean_addConst]
    linarith
  · dsimp only
    rw [sur_shift, sub_neg_eq_add]

lemma audible {d : Dial T G U W} {F : BS W} {p : Leaf T A X} {w : A → G}
    (h : Allowance a P) (hf : F.Capped 1) (loud : 2*(a+0.001) < d.throb F p w) :
    ∃ t, -1 ≤ t ∧ ∃ c, P t c ∧ c+0.0005 ≤ d.interested F p w t := by
  obtain ⟨j,n,i,r,k⟩ := h
  let g := (Set.Icc (-1:ℝ) 1).indicator (fun _ => (0.0005 : ℝ))
  have ig : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp))
  have eg : ∫ t, g t = 0.001 := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const]
    norm_num [Measure.real]
  by_contra! contra
  have z : ∫ t, d.interested F p w t ≤ ∫ t, j t + g t := by
    apply integral_mono (integrable_sur_diff ..) (i.add ig)
    intro t
    rw [Pi.add_apply]
    by_cases ht : t ∈ Set.Icc (-1:ℝ) 1
    · rw [show g t = _ from Set.indicator_of_mem ht _]
      exact (contra t ht.1 _ (k t ht.1)).le
    · rw [show g t = 0 from Set.indicator_of_notMem ht _, add_zero]
      exact (d.interested_tail F p w hf ht).trans (n t)
  rw [Dial.integral_interested, integral_add i ig, eg] at z
  linarith

end Allowance
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
