module

public import OAI.NumberTheory.Langlands.Price.CompareBasic
public import OAI.NumberTheory.Langlands.ScaleDef

/-!
# Scaling and rotating a price
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {C E : TriCat.{0}} (P : Price C) {k l α β d : ℝ}

lemma scale_ge (k α p : ℝ) (X : C) :
    (P.scale k α).Ge p X ↔ P.Ge (p-α) X := by
  constructor
  · intro h a ha
    simpa [P.scale_high] using h (a := a+α) (by linarith)
  · intro h a ha
    rw [scale_high]; exact h (by linarith)

lemma scale_upper (k α p : ℝ) (X : C) :
    (P.scale k α).upper p X = P.upper (p-α) X := rfl

lemma scale_lower (k α p : ℝ) (X : C) :
    (P.scale k α).lower p X = P.lower (p-α) X := rfl

lemma scale_piece (k α a b : ℝ) (X : C) :
    (P.scale k α).piece a b X = P.piece (a-α) (b-α) X := rfl

lemma scale_norm_Z (hk : 0 < k) (α : ℝ) (X : C) :
    ‖(P.scale k α).Z X‖ = k * ‖P.Z X‖ := by
  simp [P.scale_Z hk, abs_of_pos hk]

lemma scale_D (hk : 0 < k) (α p : ℝ) (X : C) :
    (P.scale k α).D p X = k * P.D (p-α) X := by
  rw [D, scale_upper, scale_Z _ hk, mul_assoc, turnIm_ofReal_mul, turnIm_ray_mul]; rfl

lemma scale_r (hk : 0 < k) (α p : ℝ) (X : C) :
    (P.scale k α).r p X = k * P.r (p-α) X := by
  rw [r, scale_piece, add_sub_right_comm, scale_Z _ hk, mul_assoc,
    turnIm_ofReal_mul, turnIm_ray_mul]; rfl

lemma scale_mass (hk : 0 < k) (α : ℝ) (X : C) :
    (P.scale k α).mass X = k * P.mass X := by
  symm
  apply (P.scale k α).eq_mass (m := fun X => k * P.mass X)
  · intro p A Y B t
    rw [P.mass_split (show P.IsCut (p-α) A Y B from t), mul_add]
  · intro p d Y pos width band
    have band' : P.Ioc (p-α-d) (p-α+d) Y := by
      rw [sub_right_comm p, ← add_sub_right_comm]; exact band
    rw [P.scale_norm_Z hk, mul_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left ((P.cos_mul_mass_le_narrow pos width band').trans
      (le_of_abs_le (abs_turnRe_le ..))) hk.le,
      mul_le_mul_of_nonneg_left (P.norm_Z_le_mass Y) hk.le⟩

@[simp] lemma scale_one : P.scale 1 0 = P :=
  ext_high (by simp [scale_high]) (by ext X : 1; simp [P.scale_Z one_pos])

lemma scale_scale (hk : 0 < k) (hl : 0 < l) (α β : ℝ) :
    (P.scale k α).scale l β = P.scale (k*l) (α+β) := by
  apply ext_high
  · simp [scale_high, sub_sub, add_comm]
  · ext X : 1
    rw [scale_Z _ hl, scale_Z _ hk, scale_Z _ (mul_pos hk hl), ray_add, Complex.ofReal_mul]; ring

lemma scale_inv (hk : 0 < k) (α : ℝ) :
    (P.scale k α).scale k⁻¹ (-α) = P := by
  rw [scale_scale _ hk (inv_pos.mpr hk), mul_inv_cancel₀ hk.ne', add_neg_cancel, scale_one]

lemma scale_disp (le : |α-β| ≤ d) (k l : ℝ) : (P.scale k α).Disp (P.scale l β) d := by
  constructor
  · simp only [scale_high]
    exact fun _ _ h => P.high_mono h (by linarith [(abs_le.mp le).2])
  · simp only [scale_low]
    exact fun _ _ h => P.low_mono h (by linarith [(abs_le.mp le).1])

lemma disp_scale (k α : ℝ) : P.Disp (P.scale k α) |α| := by
  simpa using P.scale_disp (show |0-α| ≤ |α| by simp) 1 k

variable {P} {P' : Price C} {F : C ⥤ E} {Q : Price E}

lemma Strict.scale (h : P.Strict Q F d) (k l α : ℝ) :
    (P.scale k α).Strict (Q.scale l α) F d := by
  constructor
  · intro p X x
    rw [scale_high, sub_right_comm]
    exact h.high x
  · intro p X x
    rw [scale_low, add_sub_right_comm]
    exact h.low x

lemma Disp.scale (h : P.Disp P' d) (k l α : ℝ) :
    (P.scale k α).Disp (P'.scale l α) d := (h.strict.scale ..).disp

lemma Display.scale (h : P.Display Q F) (hk : 0 < k) (α : ℝ) :
    (P.scale k α).Display (Q.scale k α) F :=
  (h.strict.scale ..).display h.exact (by simp [scale_Z _ hk, h.charge])

lemma Error.scale (h : P.Error P'.Z d) (hk : 0 < k) (α : ℝ) :
    (P.scale k α).Error (P'.scale k α).Z d := by
  intro X
  rw [scale_mass _ hk, scale_Z _ hk, scale_Z _ hk, ← mul_sub, norm_mul, norm_mul, norm_ray,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (h X) hk.le

lemma Close.scale (h : P.Close P' d) (hk : 0 < k) (α : ℝ) :
    (P.scale k α).Close (P'.scale k α) d where
  nonneg := h.nonneg
  disp := h.disp.scale ..
  mass X := by
    rw [scale_mass _ hk, scale_mass _ hk, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.mass X) hk.le
  mass' X := by
    rw [scale_mass _ hk, scale_mass _ hk, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.mass' X) hk.le
  error := h.error.scale hk _
  error' := h.error'.scale hk _

variable (P)

private lemma scale_close_aux (hk : 0 < k) (hl : 0 < l)
    (e : ‖l * ray β - k * ray α‖ ≤ (Real.exp d - 1)*k) :
    (P.scale k α).Error (P.scale l β).Z (Real.exp d - 1) ∧
      ∀ X, (P.scale l β).mass X ≤ Real.exp d * (P.scale k α).mass X := by
  constructor
  · intro X
    rw [scale_Z _ hk, scale_Z _ hl, scale_mass _ hk, ← sub_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul e (P.norm_Z_le_mass _) (norm_nonneg _) ((norm_nonneg _).trans e)
  · intro X
    rw [scale_mass _ hk, scale_mass _ hl, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (P.mass_nonneg _)
    have H := (norm_sub_norm_le _ _).trans e
    simp [abs_of_pos hk, abs_of_pos hl] at H
    linarith

lemma scale_close (hk : 0 < k) (hl : 0 < l) (le : |α-β| ≤ d)
    (e : ‖l * ray β - k * ray α‖ ≤ (Real.exp d - 1)*k)
    (e' : ‖l * ray β - k * ray α‖ ≤ (Real.exp d - 1)*l) :
    (P.scale k α).Close (P.scale l β) d := by
  obtain ⟨e1,m1⟩ := scale_close_aux P hk hl e
  rw [norm_sub_rev] at e'
  obtain ⟨e2,m2⟩ := scale_close_aux P hl hk e'
  exact ⟨(abs_nonneg _).trans le, P.scale_disp le .., m1,e1,m2,e2⟩

variable {P}

lemma tendsto_scale {ι : Type*} {s : Filter ι} {p : ι → Price C} {r a : ι → ℝ}
    (hp : Tendsto p s (𝓝 P)) (hr : Tendsto r s (𝓝 k)) (ha : Tendsto a s (𝓝 α)) (hk : 0 < k) :
    Tendsto (fun i => (p i).scale (r i) (a i)) s (𝓝 (P.scale k α)) := by
  rw [tendsto_iff]
  intro d hd
  have e := ((hr.ofReal.mul ((continuous_ray.tendsto _).comp ha)).sub_const (k * ray α)).norm
  rw [sub_self, norm_zero] at e
  have pos := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hd))) hk
  filter_upwards [tendsto_iff.mp hp (d/2) (half_pos hd), hr.eventually (lt_mem_nhds hk),
    e.eventually (gt_mem_nhds pos), e.eventually_lt (hr.const_mul _) pos,
    ((ha.const_sub α).abs).eventually (gt_mem_nhds (by simpa using half_pos hd : |α-α| < d/2))]
    with i c hi h h' le
  exact ((c.scale hk α).trans ((p i).scale_close hk hi le.le h.le h'.le)).mono (by linarith)

end OAI.NumberTheory.Langlands.Price
