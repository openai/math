module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Compression

/-!
# Calibration response
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching

open Matrix
variable (M : ModeAlg) {w w' : Ctx Noise}


section
variable (m : Matching w) (X : M.Sq w.pos)

lemma J_apply [DecidableEq w.pos] (i j) : m.J M i j = if i = m.swap j then 1 else 0 :=
  M.entry_apply _ _ _

@[simp]
lemma J_diag (i) : m.J M i i = 0 := by classical rw [J_apply, ite_eq_right (m.swap_ne i).symm]

lemma hermitian_J : (m.J M).IsHermitian := by
  classical
  refine Matrix.ext fun i j => ?_
  have h : j = m.swap i ↔ i = m.swap j :=
    ⟨fun hj => by rw [hj, swap_swap], fun hi => by rw [hi, swap_swap]⟩
  simp only [conjTranspose_apply, J_apply, h, apply_ite star, star_one, star_zero]

lemma J_mul : m.J M * m.J M = M.eye _ := by
  nth_rw 1 [← (m.hermitian_J M).eq]
  exact M.entry_isometry m.swap.injective

lemma psd_plus_J : M.PSD (M.eye _ + m.J M) := by
  have h := (M.psd_gram (M.eye _ + m.J M)).smul (by norm_num : (0:ℝ) ≤ 1/2)
  rw [conjTranspose_add, M.conjTranspose_eye, (m.hermitian_J M).eq,
    Matrix.add_mul, M.eye_mul, Matrix.mul_add, J_mul, M.mul_eye] at h
  convert h using 1
  module

lemma passive_diag (i) : m.passive M i i = (4/3 : ℝ) • 1 := by
  classical
  simp [passive, M.eye_apply]
lemma pd_passive : M.PD (m.passive M) := by
  have t : (0:ℝ) < 2/3 := by norm_num
  rw [passive]
  convert (M.pd_eye.smul t).add ((m.psd_plus_J M).smul t.le) using 1
  module

lemma inv_passive : M.inv (m.passive M) = M.eye _ - (1/2:ℝ) • m.J M := by
  let P := m.passive M
  let R := M.eye _ - (1/2:ℝ) • m.J M
  have h : P * R = M.eye _ := by
    unfold P R passive
    rw [Matrix.mul_sub, M.mul_eye, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      M.eye_mul, Matrix.smul_mul, Matrix.mul_smul, J_mul]
    module
  calc
    M.inv P = M.inv P * (P * R) := by rw [h, M.mul_eye]
    _ = R := by rw [← Matrix.mul_assoc, (m.pd_passive M).inv_mul_eye, M.eye_mul]

lemma schur : M.schur ((4:ℝ) • M.eye _ - X) (M.eye _) (m.passive M) = m.one M X := by
  unfold ModeAlg.schur one
  rw [M.conjTranspose_eye, M.eye_mul, M.mul_eye, inv_passive]
  module

lemma pd_two : M.PD (m.two M X) ↔ M.PD (m.one M X) := by
  rw [two, M.pd_attach_iff (m.pd_passive M), schur]

variable {M m X}

lemma det_two (h : M.PD (m.one M X)) :
    M.det (m.two M X) = M.det (m.passive M) * M.det (m.one M X) := by
  rw [two, ((pd_two ..).mpr h).det_attach, schur]

lemma inv_two (h : M.PD (m.one M X)) :
    (M.inv (m.two M X)).submatrix Sum.inl Sum.inl = M.inv (m.one M X) := by
  rw [two, ((pd_two ..).mpr h).inv_left, schur]

lemma pd_one (h : M.PD ((5/2:ℝ) • M.eye _ - X)) :
    M.PD (m.one M X) := by
  rw [one]
  convert h.add ((m.psd_plus_J M).smul (by norm_num : (0:ℝ) ≤ 1/2)) using 1
  module

end

section
variable (l : Matching w) (r : Matching w') (e : w.Iso w')

lemma J_pair (x y : Noise) :
    (pair x y).J M = M.attach 0 (M.eye Unit) 0 := by
  classical
  change M.entry (Equiv.sumComm Unit Unit) = _
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [ModeAlg.attach, M.eye_apply]

lemma J_join :
    (l.join r).J M = M.attach (l.J M) 0 (r.J M) := by
  classical
  change M.entry (l.swap.sumCongr r.swap) = _
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [ModeAlg.attach, J_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma J_reindex :
    (l.reindex e).J M = (l.J M).submatrix e.equiv.symm e.equiv.symm := by
  classical
  refine Matrix.ext fun i j => ?_
  simp [submatrix_apply, J_apply, swap_reindex, Equiv.trans_apply,
    e.equiv.symm_apply_eq]

lemma passive_pair (x y : Noise) :
    (pair x y).passive M = M.attach
      ((4/3:ℝ) • M.eye Unit) ((2/3:ℝ) • M.eye Unit) ((4/3:ℝ) • M.eye Unit) := by
  rw [passive, J_pair, M.eye_attach, ← M.attach_smul, ← M.attach_smul, ← M.attach_add]
  simp

lemma passive_join :
    (l.join r).passive M = M.attach (l.passive M) 0 (r.passive M) := by
  unfold passive
  rw [J_join, M.eye_attach, ← M.attach_smul, ← M.attach_smul, ← M.attach_add]
  simp

lemma passive_reindex :
    (l.reindex e).passive M = (l.passive M).submatrix e.equiv.symm e.equiv.symm := by
  unfold passive
  rw [J_reindex, ← M.eye_submatrix e.equiv.symm.injective]
  rfl

lemma one_join (X : M.Sq w.pos) (Y : M.Sq w'.pos) :
    (l.join r).one M (M.attach X 0 Y) = M.attach (l.one M X) 0 (r.one M Y) := by
  unfold one
  rw [J_join, M.eye_attach, ← M.attach_smul, ← M.attach_smul, ← M.attach_sub,
    ← M.attach_add]
  simp

lemma one_reindex (X : M.Sq w.pos) :
    (l.reindex e).one M (X.submatrix e.equiv.symm e.equiv.symm) =
      (l.one M X).submatrix e.equiv.symm e.equiv.symm := by
  unfold one
  rw [J_reindex, ← M.eye_submatrix e.equiv.symm.injective]
  rfl

end

variable (w w')

lemma center_apply [DecidableEq w.pos] (i j) :
    center M w i j = if i = j then (3 - (w.lab i).val) • 1 else 0 := by
  simp [center, diagonal_apply]

lemma center_leaf (x : Noise) :
    center M (.leaf x) = (3 - x.val) • M.eye Unit := by
  classical
  refine Matrix.ext fun _ _ => ?_
  change center M (.leaf x) () () = ((3 - x.val) • M.eye Unit) () ()
  rw [center_apply, ite_eq_left rfl, Matrix.smul_apply, M.eye_apply, ite_eq_left rfl]

lemma center_pair :
    center M (w.pair w') = M.attach (center M w) 0 (center M w') := by
  classical
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [center_apply, ModeAlg.attach]
  · exact if_congr (Sum.inl.injEq ..).to_iff rfl rfl
  · exact if_congr (Sum.inr.injEq ..).to_iff rfl rfl

lemma center_submatrix (e : w'.Emb w) :
    (center M w).submatrix e e = center M w' := by
  classical
  refine Matrix.ext fun i j => ?_
  simp [center_apply, e.injective.eq_iff, e.lab]

lemma center_gt : M.PD (center M w - M.eye _) := by
  induction w using Ctx.induction with
  | one => exact M.pd_of_isEmpty (ι := Empty) _
  | leaf x =>
    rw [center_leaf]
    have hx : 0 < (3 - x.val) - 1 := by linarith [x.property.2]
    convert (M.pd_eye (ι := Unit)).smul hx using 1
    rw [sub_smul ((3:ℝ) - _), one_smul]
  | pair _ _ ha hb =>
    rw [center_pair, M.eye_attach, ← M.attach_sub, sub_zero]
    exact ha.attach_zero hb

lemma center_lt : M.PD ((5/2:ℝ) • M.eye _ - center M w) := by
  induction w using Ctx.induction with
  | one => exact M.pd_of_isEmpty (ι := Empty) _
  | leaf x =>
    rw [center_leaf, ← sub_smul]
    exact M.pd_eye.smul (by linarith [x.property.1])
  | pair _ _ ha hb =>
    rw [center_pair, M.eye_attach, ← M.attach_smul, ← M.attach_sub, sub_zero, smul_zero]
    exact ha.attach_zero hb

variable {w w'}

lemma pd_one_center (m : Matching w) : M.PD (m.one M (center M w)) :=
  pd_one (center_lt ..)

lemma one_pair (x y : Noise) :
    (pair x y).one M (center M _) =
      M.attach (x.val • M.eye Unit) ((1/2:ℝ) • M.eye Unit) (y.val • M.eye Unit) := by
  rw [one, center_pair, center_leaf, center_leaf, J_pair, M.eye_attach,
    ← M.attach_smul, ← M.attach_smul, ← M.attach_sub, ← M.attach_add]
  simp [sub_smul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching
