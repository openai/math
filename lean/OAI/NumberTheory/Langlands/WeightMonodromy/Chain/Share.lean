module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template.Center

/-!
# Chain radial shares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square Set

lemma log_perturb {x y δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h : |y - x| ≤ δ * x / 2) :
    0 < y ∧ ∃ e, |e| ≤ δ ∧ y = Real.exp e * x := by
  rw [abs_le] at h
  have hy : x / 2 ≤ y := by linarith only [h.1, mul_le_mul_of_nonneg_right hδ' hx.le]
  have hy0 := (half_pos hx).trans_le hy
  have hz := div_pos hy0 hx
  refine ⟨hy0, Real.log (y / x), ?_, by rw [Real.exp_log hz, div_mul_cancel₀ _ hx.ne']⟩
  rw [abs_le]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hz)
    rw [inv_div, le_sub_comm, div_le_iff₀ hy0]
    linarith only [h.1, mul_le_mul_of_nonneg_left hy hδ]
  · refine (Real.log_le_sub_one_of_pos hz).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hx]
    linarith only [h.2, mul_nonneg hδ hx.le]

namespace Template

variable {X : ℝ} {t : Template X} {m j : ℕ} (h : Large X)
include h

private lemma sep_noise :
    4 * rad X ≤ drift X / 2 * (gap X / (2*X)) / 2 := by
  have h0 := h.pos
  rw [le_div_iff₀ (by norm_num), div_mul_div_comm, le_div_iff₀ (by positivity)]

  rw [show 4 * rad X * 2 * _ = X * (32 * rad X) by ring, drift, gap, ← pow_add]
  have a : 32 * rad X ≤ X⁻¹ ^ 2901 :=
    h.mul_ip_le (by norm_num) (show 2901 < 3200 by decide)
  exact (mul_le_mul_of_nonneg_left a h0.le).trans (h.mul_ip_le' le_rfl (by decide))

private lemma sep_perturb {A B a b : ℝ} (hsep : gap X / (2*X) ≤ A - B)
    (ha : |a - A| ≤ 2 * rad X) (hb : |b - B| ≤ 2 * rad X) :
    0 < a - b ∧ ∃ e, |e| ≤ drift X / 2 ∧ a - b = Real.exp e * (A - B) := by
  have h0 := h.pos
  have hd := h.drift_pos
  apply log_perturb ((div_pos h.gap_pos (by positivity)).trans_le hsep)
    (by positivity) (by linarith only [h.drift_one])
  calc
    _ ≤ 4 * rad X := by
      rw [abs_le]
      obtain ⟨_,_⟩ := abs_le.mp ha
      obtain ⟨_,_⟩ := abs_le.mp hb
      constructor <;> linarith
    _ ≤ _ := (sep_noise h).trans (by gcongr)

lemma sep_drive (hj : j ≤ m) {a b} (ha : a ∈ t.strip m j) (hb : b ∈ t.drive) :
    0 < a.2 - b.2 ∧ ∃ e, |e| ≤ drift X / 2 ∧
      a.2 - b.2 = Real.exp e * (t.center m j - (t.θ - gap X)) := by
  refine sep_perturb h (le_trans ?_ (t.center_sep h hj)) (strip_width h ha)
    ((t.mem_zone.mp hb).2.trans ?_)
  · exact div_le_self h.gap_pos.le (by linarith only [h.one])
  · linarith only [h.rad_pos]

lemma sep_step (hm : (m : ℝ) ≤ X) (hj : j < m)
    {a c} (ha : a ∈ t.strip m j) (hc : c ∈ t.strip m (j+1)) :
    0 < a.2 - c.2 ∧ ∃ e, |e| ≤ drift X / 2 ∧
      a.2 - c.2 = Real.exp e * (t.center m j - t.center m (j+1)) := by
  refine sep_perturb h ?_ (strip_width h ha) (strip_width h hc)
  refine (div_le_div_of_nonneg_left h.gap_pos.le (h.weight_pos (j+1))
    ((weight_mono hj).trans (h.weight_le hm))).trans ?_
  rw [div_le_iff₀' (h.weight_pos _), t.center_step h]
  exact t.center_sep h hj.le

omit h in
private lemma share_ratio {A C a c f g w W u r : ℝ} (ha : 0 < a)
    (ha' : a = Real.exp f * A) (hc' : c = Real.exp g * C)
    (hf : |f| ≤ drift X / 2) (hg : |g| ≤ drift X / 2)
    (hW : 0 < W) (hwt : w * A = W * C) (hu : u * a = r * c) :
    ∃ e, |e| ≤ drift X ∧ u = r * Real.exp e * w / W := by
  refine ⟨g - f, ?_, ?_⟩
  · exact (abs_sub g f).trans (by linarith only [hg, hf])
  · rw [eq_div_iff hW.ne']
    apply mul_right_cancel₀ ha.ne'
    calc
      u * W * a = r * c * W := by rw [← hu, mul_right_comm]
      _ = r * Real.exp g * (W * C) := by rw [hc']; ring
      _ = r * Real.exp (g - f) * w * a := by
        rw [← hwt, ha', show Real.exp g = Real.exp (g-f) * Real.exp f by
          rw [← Real.exp_add, sub_add_cancel]]
        ring

lemma shares' (hm : (m : ℝ) ≤ X) (hj : j < m)
    {a b c} (ha : a ∈ t.strip m j) (hb : b ∈ t.drive) (hc : c ∈ t.strip m (j+1))
    {r u v : ℝ} (hr : u + v = r) (he : u * a.2 + v * b.2 = r * c.2) :
    ∃ e f, |e| ≤ drift X ∧ |f| ≤ drift X ∧
      u = r * Real.exp e * weight X j / weight X (j + 1) ∧
      v = r * Real.exp f / weight X (j + 1) := by
  obtain ⟨pos,_,h₁,E₁⟩ := sep_drive h hj.le ha hb
  obtain ⟨_,_,h₂,E₂⟩ := sep_drive h hj hc hb
  obtain ⟨_,_,h₃,E₃⟩ := sep_step h hm hj ha hc
  have hu : u * (a.2 - b.2) = r * (c.2 - b.2) := by
    rw [mul_sub r, ← he, ← hr]; ring
  have hv : v * (a.2 - b.2) = r * (a.2 - c.2) := by
    rw [mul_sub r, ← he, ← hr]; ring
  obtain ⟨e,he',Eu⟩ := share_ratio pos E₁ E₂ h₁ h₂ (h.weight_pos _)
    ((t.center_balance h m j).trans (t.center_balance h m (j+1)).symm) hu
  obtain ⟨f,hf,Ev⟩ := share_ratio pos E₁ E₃ h₁ h₃ (h.weight_pos _)
    ((one_mul _).trans (t.center_step h m j).symm) hv
  rw [mul_one] at Ev
  exact ⟨e,f,he',hf,Eu,Ev⟩

end Template
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
