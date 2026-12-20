module

public import OAI.NumberTheory.ShaAV.SF.Jets.Mount
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.ShaFiniteness.Op.Division

/- Modified from ShaFiniteness.Jets.PShift; see also credits in ShaFiniteness. -/

/-!
# Probe translation in the operator algebra

Truncate its tail outside the band using the powers of p from
`translate_small`. Compare this decay to the power scale of `DivAt`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits NSA Pas Growth

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s)

@[internal] def shiftMat (D : ActDataV u) (s : ℝ) :
    HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  ★[k := u.k D.n s](translate (D.arena.p.val : D.K) k)

def shift : D.script.R :=
  mount D.script W.probe (shiftMat D s)

include W in
/-- Band decay meets the desired divisibility threshold. -/
lemma decay (t : ℕˢ) (ht : band D.n s ≤ t) :
    ★[e := qLog D.n D.arena.p (10*s*u.P)](((D.arena.p.val : ℝ)⁻¹)^t ≤ Real.exp (-e)) := by
  have hs := W.pos
  have hn : 0 < (D.n : ℝˢ) := by trop [D.large]
  have h₁ : qLog D.n D.arena.p (10*s*u.P) / D.n < std (20*s*u.P) := by
    have h := ((qLog_hasSt D.large D.arena.p (10*s*u.P)).lt (HasSt.of_std (20*s*u.P))).mp
      (by nlinarith [mul_pos hs u.P_pos])
    exact lt_of_not_ge (fun he => h (.of_le he))
  rw [div_lt_iff₀ hn] at h₁
  standardize with h₁ ht
  have ht' : 20 * s * _ ≤ (t : ℝ) := Nat.ceil_le.mp ht
  have hp := D.arena.p.property.pos
  rw [Real.exp_neg, inv_pow, ← Real.exp_log (show 0 < (D.arena.p.val : ℝ)^t by positivity),
    Real.log_pow]
  apply inv_anti₀ (Real.exp_pos _)
  rw [Real.exp_le_exp]
  refine le_trans h₁.le (le_trans (le_of_eq ?_) (mul_le_mul ht' D.arena.p_large u.P_pos.le
    (Nat.cast_nonneg _)))
  ring

lemma shift_good : W.shift.Good D.n := by
  let c := Real.log (D.arena.p.val * 2)
  have hp : 1 ≤ D.arena.p.val * (2:ℝ) := by
    have : 1 < (D.arena.p.val : ℝ) := by exact_mod_cast D.arena.p.property.one_lt
    linarith
  refine (W.gauge.good_of W.shift (c := c) (Real.log_nonneg hp) ?_ ?_ mount_pure).1
  · change Op.Bdd (mount D.script W.probe _) (std c * u.k D.n s)
    rw [mount_apply, Op.inflate_bdd]
    standardize
    intro i j g v
    classical
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · refine (translate_arch v _ i j).trans (le_of_eq ?_)
      rw [mul_comm c, Real.exp_nat_mul]
      unfold c
      rw [Real.exp_log (one_pos.trans_le hp)]
    · simp [Real.exp_nonneg]
  · rw [shift, mount_apply, Op.inflate_integral]
    standardize
    intro i j g
    classical
    rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact translate_integral (isIntegral_natCast _) i j
    · exact isIntegral_zero

variable (v : FinEmb D.K D.arena.p)

lemma shift_robust : Robust v W.shift := by
  apply mount_robust
  standardize
  refine ⟨translate_unit .., fun i j => finEmb_norm_le_one v
    ⟨_, translate_integral (isIntegral_natCast _) i j⟩, ?_⟩
  intro i j
  have e (x : D.K) (k) : Ring.inverse (translate x k) = translate (-x) k := by
    apply (translate_unit x k).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (translate_unit ..), translate_inverse]
  rw [e]
  exact finEmb_norm_le_one v ⟨_, translate_integral (isIntegral_natCast _).neg i j⟩

include W in
lemma divAt_decay {X : D.script.R}
    (h : ∀ i j g, X.coeff i j g ≠ 0 → ∃ t : ℕˢ, band D.n s ≤ t ∧
      Op.vn v (X.coeff i j g) ≤ ★(((D.arena.p.val : ℝ)⁻¹)^t)) :
    X.DivAt D.n v (10*s*u.P) := by
  refine Op.divAt_iff.mpr (fun i j g => ?_)
  by_cases hz : X.coeff i j g = 0
  · rw [hz]
    standardize
    simp [Real.exp_nonneg]
  obtain ⟨t,ht,ht'⟩ := h i j g hz
  have hd := W.decay t ht
  standardize with ht' hd
  exact ht'.trans hd

@[internal] private def narrowMat (D : ActDataV u) (s : ℝ) :
    HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  ★[A := shiftMat D s, t := band D.n s](Matrix.of fun i j =>
    if i.val ≤ j.val + t then A i j else 0)

private lemma shift_narrow :
    (W.shift - mount D.script W.probe (narrowMat D s)).DivAt D.n v (10*s*u.P) := by
  rw [shift, ← map_sub]
  refine W.divAt_decay v (fun i j g h => ?_)
  have he := mount_coeff h
  rw [he] at h ⊢
  generalize W.probe i = a, W.probe j = b at *
  standardize with h
  simp only [Matrix.sub_apply, Matrix.of_apply] at h ⊢
  split_ifs at h ⊢
  · exact (h (sub_self _)).elim
  · rw [sub_zero]
    exact ⟨_, by omega, translate_small v a b⟩

lemma shift_translate : TranslateV W v W.shift := by
  have ph : W.shift.Pure := mount_pure
  obtain ⟨hu,ha⟩ := W.shift_robust v
  refine ⟨⟨⟨_, rfl⟩,ph,W.shift_good.rat,hu⟩,ph.inverse,ha,_,?_,mount_pure,
    W.shift_narrow v,fun x y g h => ?_⟩
  · have ht := (W.shift_narrow v).integralAt (mul_nonneg
      (mul_nonneg (by norm_num) W.pos.le) u.P_pos.le)
    exact ⟨mount_pure.supp, by simpa using ha.1.integral.sub ht⟩
  · rw [mount_coeff h] at h
    generalize W.probe x = a, W.probe y = b at h ⊢
    standardize with h
    exact of_not_not (fun e => h (by rw [Matrix.of_apply, if_neg e]))

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
