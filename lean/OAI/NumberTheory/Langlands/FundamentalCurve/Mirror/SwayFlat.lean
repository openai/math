module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sway
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Zero energy costs for flat cells. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open scoped NNReal
set_option autoImplicit false

variable [Degree.EnergyAPI.{0}]
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {D : Degree L} {x y : L} {t r b e : ℝ}

open MeasureTheory Set

omit [Degree.EnergyAPI] in
private lemma flat_pos (ht : D ⊤ = 0) (hn : ∀ x, D x ≤ 0)
    {t : ℝ} (hp : 0 ≤ t) : D.profit t + D.loss t ≤ 0 := by
  have hn0 : D.profit 0 ≤ 0 := D.profit_le (fun x => by simpa using hn x)
  have h := D.profit_sub_le (neg_nonpos.mpr hp)
  rw [Degree.loss,Degree.total,ht,EReal.toReal_zero]
  linarith [D.profit_antitone hp]

lemma energy_zero (ht : D ⊤ = 0) (hn : ∀ x, D x ≤ 0) : D.energy = 0 := by
  rw [D.ef.energy_eq]
  have he : ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (D.profit t + D.loss t) = 0 := by
    rw [← lintegral_zero (μ:=volume.restrict (Ici (0:ℝ)))]
    exact setLIntegral_congr_fun measurableSet_Ici (fun _ hx =>
      ENNReal.ofReal_of_nonpos (flat_pos ht hn hx))
  rw [he,mul_zero]


lemma RMS.centered_rev
    (hf : (D + Degree.flat (-t)).hn.L2) (he : (D + Degree.flat (-t)).energy.toReal = e) :
    RMS D t (rk (⊤ : L)) (D.total - t * rk (⊤ : L)) e := by
  have hd := (Degree.ef _ |>.add_flat t hf).1
  have h : D + Degree.flat (-t) + Degree.flat t = D := by
    ext x
    rw [Degree.add_apply,Degree.add_apply,add_assoc,Degree.flat_apply,Degree.flat_apply,
      ← EReal.coe_add,neg_mul,neg_add_cancel,EReal.coe_zero,add_zero]
  rw [h] at hd
  refine ⟨hd,rfl,rfl,?_⟩
  rw [← he,(D.ef.add_flat (-t) hd).2]; ring

lemma RMS.flat
    (ht : D ⊤ = ↑(t * rk (⊤ : L))) (hn : ∀ x, D x ≤ ↑(t * rk x)) :
    RMS D t (rk (⊤ : L)) 0 0 := by
  have hz (x : L) : (↑(t*rk x) : EReal) + Degree.flat (-t) x = 0 := by
    rw [Degree.flat_apply,← EReal.coe_add,neg_mul,add_neg_cancel,EReal.coe_zero]
  have he : (D + Degree.flat (-t)).energy = 0 :=
    energy_zero (by rw [Degree.add_apply,ht,hz]) (fun x =>
      (add_le_add (hn x) le_rfl).trans_eq (hz x))
  have h := RMS.centered_rev (D:=D) (t:=t)
    (by rw [← Degree.energy_lt_top,he]; simp) ((congrArg ENNReal.toReal he).trans ENNReal.toReal_zero)
  rw [Degree.total,ht,EReal.toReal_coe,sub_self] at h
  exact h


lemma Sway.flat (l : x ≤ y) (hx : D x ≠ ⊥)
    (ht : D y = D x + ↑(t * (rk y-rk x)))
    (hn : ∀ z, x ≤ z → z ≤ y → D z ≤ D x + ↑(t * (rk z-rk x))) :
    Sway D x y t (rk y-rk x) 0 0 := by
  have hy : D y ≠ ⊥ := by
    rw [ht,EReal.add_ne_bot_iff]
    exact ⟨hx,EReal.coe_ne_bot _⟩
  have h (r : EReal) : D x + r - D x = r := by
    rw [add_comm,sub_eq_add_neg,add_assoc,← D.coe_of_ne_bot hx,← EReal.coe_neg,
      ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]
  exact ⟨l,hx,hy,RMS.flat
    (by rw [Degree.slice_apply,RankIcc.val_top,ht,h]; rfl)
    (fun z => (add_le_add (hn z.val z.lower z.upper) le_rfl).trans_eq (h _))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
