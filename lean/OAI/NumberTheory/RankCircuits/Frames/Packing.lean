module

public import OAI.NumberTheory.RankCircuits.Frames.Minimum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Box packing and Minkowski for real frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]


omit [DecidableEq n] in
def cube (a b : ℝ) : Set (n → ℝ) := Set.univ.pi fun _ => Set.Ico a b

section
omit [DecidableEq n]

omit [Fintype n] in
theorem mem_cube {a b : ℝ} {x : n → ℝ} :
    x ∈ cube a b ↔ ∀ i, a ≤ x i ∧ x i < b := by simp [cube, Set.mem_pi]

theorem measurable_cube (a b : ℝ) : MeasurableSet (cube (n := n) a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube (a b : ℝ) :
    volume (cube (n := n) a b) = ENNReal.ofReal (b-a) ^ Fintype.card n := by
  simpa [cube] using (Real.volume_pi_Ico (a := fun _ : n => a) (b := fun _ => b))

omit [Fintype n] in
theorem mem_unit (x : n → ℝ) (z : n → ℤ) :
    x - zv z ∈ cube 0 1 ↔ (fun i => ⌊x i⌋) = z := by
  simp [mem_cube, funext_iff, Int.floor_eq_iff, sub_lt_iff_lt_add', sub_nonneg]

omit [Fintype n] in
theorem pack_unit_cover (x : n → ℝ) : ∃ z, x - zv z ∈ cube 0 1 :=
  ⟨_, (mem_unit ..).mpr rfl⟩

theorem volume_le_of_pack {S : Set (n → ℝ)} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x - y = zv z → z = 0) :
    volume S ≤ 1 := by
  let f (z : n → ℤ) := {x | x ∈ S ∧ x - zv z ∈ cube 0 1}
  let g z := (· + zv z) ⁻¹' f z
  have cover : S ⊆ ⋃ z, f z := by
    intro x hx
    obtain ⟨z,hz⟩ := pack_unit_cover x
    exact Set.mem_iUnion.mpr ⟨z, hx,hz⟩
  have disj : Pairwise (Function.onFun Disjoint g) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    have e := h (x + zv z) hz.1 (x + zv w) hw.1 (z-w) (by simp)
    exact ne (sub_eq_zero.mp e)
  have meas (z) : MeasurableSet (g z) :=
    (hS.inter ((measurable_cube ..).preimage (measurable_id.sub_const _))).preimage
      (measurable_id.add_const _)
  calc
    _ ≤ ∑' z, volume (f z) := (measure_mono cover).trans (measure_iUnion_le _)
    _ = ∑' z, volume (g z) := tsum_congr fun z => (measure_preimage_add_right ..).symm
    _ = volume (⋃ z, g z) := (measure_iUnion disj meas).symm
    _ ≤ volume (cube (n := n) 0 1) := measure_mono (Set.iUnion_subset fun z x hx => by
      have h' : (x + zv z) - zv z ∈ cube 0 1 := hx.2
      simpa using h')
    _ = 1 := by simp [volume_cube]
end

def box (g : GL n ℝ) (a b : ℝ) := (g.val *ᵥ ·) ⁻¹' cube a b

theorem measurable_box (g : GL n ℝ) (a b : ℝ) : MeasurableSet (box g a b) :=
  (measurable_cube ..).preimage (by fun_prop)

theorem volume_box (g : GL n ℝ) {a b : ℝ} (h : a ≤ b) :
    volume (box g a b) = ENNReal.ofReal ((b-a)^Fintype.card n / |g.val.det|) := by
  change volume ((toLin' g.val) ⁻¹' cube a b) = _
  rw [← Measure.map_apply _ (measurable_cube ..),
    Real.map_matrix_volume_pi_eq_smul_volume_pi (GeneralLinearGroup.det_ne_zero g),
    Measure.smul_apply, volume_cube, smul_eq_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr h) _), ENNReal.ofReal_pow (sub_nonneg.mpr h),
    abs_inv, mul_comm]
  fun_prop

/-- Form represented by a frame. -/
def gram (g : GL n ℝ) : SPD n := (1 : SPD n).pull g

theorem eval_gram (g : GL n ℝ) (x : n → ℝ) :
    (gram g).eval x = (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) := by simp [gram, eval_pull]

theorem mat_gram (g : GL n ℝ) : (gram g).mat = g.valᵀ * g.val := by simp [gram, mat_pull]

theorem det_gram (g : GL n ℝ) : (gram g).mat.det = g.val.det^2 := by
  simp [mat_gram, det_mul, sq]

theorem pull_gram (g k : GL n ℝ) : (gram g).pull k = gram (g*k) := pull_pull ..

theorem inv_gram (g : GL n ℝ) : (gram g)⁻¹ = gram (star g⁻¹) := by
  rw [gram, inv_pull, gram, show (1 : SPD n)⁻¹ = 1 from gl_injective (by simp)]

theorem minkowski [Nonempty n] (p : SPD n) :
    (minSq p / Fintype.card n) ^ Fintype.card n ≤ p.mat.det := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  let c : ℝ := Fintype.card n
  have cp : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let t := √(minSq (gram g) / c)
  have tp : 0 < t := Real.sqrt_pos.2 (div_pos (minSq_pos _) cp)
  have e : t^2 = minSq (gram g) / c := Real.sq_sqrt (div_pos (minSq_pos _) cp).le
  have v : volume (box g 0 t) ≤ 1 := by
    apply volume_le_of_pack (measurable_box ..)
    intro x hx y hy z h
    by_contra ne
    have lower := minSq_le (gram g) ne
    rw [← h, eval_gram, mulVec_sub] at lower
    apply lower.not_gt
    calc
      _ < ∑ _ : n, t^2 := by
        unfold dotProduct
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have X := mem_cube.mp hx i
        have Y := mem_cube.mp hy i
        rw [Pi.sub_apply, ← sq, sq_lt_sq, abs_of_pos tp, abs_lt]
        constructor <;> linarith
      _ = _ := by
        simp [e]; exact mul_div_cancel₀ _ cp.ne'
  rw [volume_box g tp.le, sub_zero, ENNReal.ofReal_le_one,
    div_le_one (abs_pos.mpr (GeneralLinearGroup.det_ne_zero _))] at v
  change (minSq (gram g) / c)^_ ≤ _
  rw [← e, pow_right_comm, det_gram, ← sq_abs g.val.det]
  exact pow_le_pow_left₀ (pow_nonneg tp.le _) v _

theorem minSq_mul_dual [Nonempty n] (p : SPD n) :
    minSq p * minSq p⁻¹ ≤ (Fintype.card n : ℝ)^2 := by
  have c : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := mul_le_mul (minkowski p) (minkowski p⁻¹)
    (pow_nonneg (div_nonneg (minSq_pos _).le c.le) _) p.det_pos.le
  rw [← mul_pow, div_mul_div_comm, ← sq, mat_inv, det_nonsing_inv,
    Ring.inverse_eq_inv, mul_inv_cancel₀ p.det_pos.ne'] at h
  rw [← div_le_one (by positivity)]
  by_contra! gt
  exact (one_lt_pow₀ gt (Fintype.card_pos (α := n)).ne').not_ge h

def ballPts (g : GL n ℝ) (R : ℝ) : Set (n → ℤ) :=
  {z | ‖g.val *ᵥ zv z‖ ≤ R}

theorem finite_ballPts (g : GL n ℝ) (R : ℝ) : (ballPts g R).Finite := by
  refine (finite_z_sublevel (gram g) (Fintype.card n * R^2)).subset ?_
  intro z hz
  change (_ : ℝ) ≤ _
  rw [eval_gram]
  exact (dot_le_sup_sq _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (Nat.cast_nonneg _))

open Filter in
theorem card_ballPts (g : GL n ℝ) : ∀ᶠ R in atTop,
    (Nat.card (ballPts g R) : ℝ) ≤ (4*R)^Fintype.card n / |g.val.det| := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : n → ℝ) 1).bddAbove_image
    (show ContinuousOn (fun x => ‖g.val *ᵥ x‖) _ by fun_prop)
  filter_upwards [eventually_gt_atTop K, eventually_ge_atTop 0] with R hR hR0
  let := (finite_ballPts g R).fintype
  let f (z : ballPts g R) := (· - zv z.val) ⁻¹' cube 0 1
  have m z : MeasurableSet (f z) := (measurable_cube ..).preimage (by fun_prop)
  have v z : volume (f z) = 1 := by
    unfold f
    simp [sub_eq_add_neg, measure_preimage_add_right, volume_cube]
  have d : Pairwise (Function.onFun Disjoint f) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    exact ne (Subtype.ext (((mem_unit x z.val).mp hz).symm.trans ((mem_unit x w.val).mp hw)))
  have sub : (⋃ z, f z) ⊆ box g (-(2*R)) (2*R) := by
    apply Set.iUnion_subset
    intro z x hx
    have b : ‖g.val *ᵥ (x - zv z.val)‖ ≤ K := by
      apply hK
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h := mem_cube.mp hx i
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.le
    have t : ‖g.val *ᵥ x‖ < 2*R := by
      rw [← sub_add_cancel x (zv z.val), mulVec_add, two_mul]
      exact (norm_add_le ..).trans_lt (add_lt_add_of_lt_of_le (b.trans_lt hR) z.property)
    apply mem_cube.mpr
    intro i
    have h := (norm_le_pi_norm _ i).trans_lt t
    rw [Real.norm_eq_abs, abs_lt] at h
    exact ⟨h.1.le, h.2⟩
  have bound := measure_mono (μ := volume) sub
  rw [measure_iUnion d m, tsum_fintype, volume_box g (by linarith),
    show 2*R - -(2*R) = 4*R by ring] at bound
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simpa [v, Nat.card_eq_fintype_card] using bound

end OAI.NumberTheory.RankCircuits.Frames
