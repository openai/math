module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real arithmetic on a Puiseux mesh

`depth e h i` = pairing of a vector of weights/depths/slopes with
a vector on the Puiseux mesh: ∑ h ⬝ (i/e).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Real

variable {J : Type*} [Fintype J] (e : J → ℕ+)

def depth (h : J → ℝ) (i : J → ℤ) : ℝ :=
  ∑ j, (h j / (e j : ℕ)) * (i j : ℝ)

@[simp] theorem depth_zero_right (h) : depth e h 0 = 0 := by simp [depth]
@[simp] theorem depth_zero_left (i) : depth e 0 i = 0 := by simp [depth]

theorem depth_add_right (h) (i k) :
    depth e h (i + k) = depth e h i + depth e h k := by
  simp [depth, mul_add, Finset.sum_add_distrib]

theorem depth_add_left (h g) (i) :
    depth e (h + g) i = depth e h i + depth e g i := by
  simp [depth, add_div, add_mul, Finset.sum_add_distrib]

theorem depth_sub_right (h) (i k) :
    depth e h (i - k) = depth e h i - depth e h k := by
  simp [depth, mul_sub, Finset.sum_sub_distrib]

theorem depth_sub_left (h g) (i) :
    depth e (h - g) i = depth e h i - depth e g i := by
  simp [depth, sub_div, sub_mul, Finset.sum_sub_distrib]

theorem depth_neg_right (h) (i) : depth e h (-i) = -depth e h i := by simp [depth]
theorem depth_neg_left (h) (i) : depth e (-h) i = -depth e h i := by simp [depth, neg_div]

theorem depth_smul (c : ℝ) (h) (i) : depth e (c • h) i = c * depth e h i := by
  simp [depth, mul_div_assoc, mul_assoc, Finset.mul_sum]

theorem depth_nsmul (h) (n : ℕ) (i) :
    depth e h (n • i) = n * depth e h i := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, depth_add_right, ih, Nat.cast_succ, add_mul, one_mul]

theorem depth_mono_left {h g i} (hle : h ≤ g) (hi : 0 ≤ i) :
    depth e h i ≤ depth e g i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hle j) (by positivity)) (by exact_mod_cast (show 0 ≤ i j from hi j))

theorem depth_mono_right {h i k} (hh : 0 ≤ h) (hle : i ≤ k) :
    depth e h i ≤ depth e h k :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (hle j)) (div_nonneg (hh j) (by positivity))

theorem depth_nonneg {h i} (hh : 0 ≤ h) (hi : 0 ≤ i) :
    0 ≤ depth e h i := by
  simpa using depth_mono_left e hh hi

def rad (h : J → ℝ) (j : J) := exp (-(h j / (e j : ℕ)))

omit [Fintype J] in
@[simp] theorem rad_pos (h j) : 0 < rad e h j := exp_pos _

omit [Fintype J] in
theorem rad_lt_one {h j} (hh : 0 < h j) : rad e h j < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hh (by exact_mod_cast (e j).pos)))

theorem mon_rad (h) (i) : mon (rad e h) i = exp (-depth e h i) := by
  rw [mon, depth, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  apply (log_injOn_pos (zpow_pos (rad_pos ..) _) (exp_pos _))
  rw [log_zpow, rad, log_exp, log_exp]
  ring

variable {W : Type*} [NormedField W] {z : J → W}

theorem norm_mon_le {h i} (hle : ∀ j, ‖z j‖ ≤ rad e h j)
    (heq : ∀ j, i j < 0 → ‖z j‖ = rad e h j) :
    ‖mon z i‖ ≤ exp (-depth e h i) := by
  rw [← mon_rad, mon, mon, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_zpow]
  rcases lt_or_ge (i j) 0 with hneg|hpos
  · rw [heq j hneg]
  exact zpow_le_zpow_left₀ hpos (norm_nonneg _) (hle j)

theorem norm_mon {h} (hz : ∀ j, ‖z j‖ = rad e h j) (i) :
    ‖mon z i‖ = exp (-depth e h i) := by
  rw [← mon_rad]
  simp_rw [mon, norm_prod, norm_zpow, hz]

/-- Log geometric cost over the mesh. -/
def geo (h : J → ℝ) : ℝ :=
  ∑ j, log (1 - rad e h j)⁻¹

theorem geo_nonneg {h} (hh : ∀ j, 0 < h j) : 0 ≤ geo e h :=
  Finset.sum_nonneg fun j _ => log_nonneg
    (one_le_inv₀ (sub_pos.mpr (rad_lt_one e (hh j))) |>.mpr
      (sub_le_self _ (rad_pos ..).le))

theorem sum_geo {h} (hh : ∀ j, 0 < h j) (m : J → ℤ)
    (s : Finset (J → ℤ)) (hs : ∀ i ∈ s, 0 ≤ i + m) :
    ∑ i ∈ s, exp (-depth e h (i + m)) ≤ exp (geo e h) := by
  classical
  let t (j : J) := s.image fun i => (i + m) j
  have bound (j : J) : ∑ k ∈ t j, rad e h j ^ k ≤ (1 - rad e h j)⁻¹ := by
    have b (k) (hk : k ∈ t j) : 0 ≤ k := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      exact hs i hi j
    have H := hasSum_geometric_of_lt_one (rad_pos ..).le (rad_lt_one e (hh j))
    rw [← H.tsum_eq]
    refine le_trans ?_ (H.summable.sum_le_tsum ((t j).image Int.toNat)
      (fun _ _ => pow_nonneg (rad_pos ..).le _))
    rw [Finset.sum_image (g := Int.toNat)]
    · exact Finset.sum_le_sum fun k hk => by
        rw [← zpow_natCast, Int.toNat_of_nonneg (b k hk)]
    · intro k hk k' hk' he
      rw [← Int.toNat_of_nonneg (b k hk), he, Int.toNat_of_nonneg (b k' hk')]
  calc
    _ = ∑ i ∈ s.image (· + m), exp (-depth e h i) := by
        rw [Finset.sum_image (add_left_injective m).injOn]
    _ ≤ ∑ i ∈ Fintype.piFinset t, exp (-depth e h i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (exp_pos _).le)
        intro i hi
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
        exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hx
    _ = ∏ j, ∑ k ∈ t j, rad e h j ^ k := by
        simp_rw [← mon_rad, mon, Finset.prod_univ_sum]
    _ ≤ _ := by
        rw [geo, exp_sum]
        refine Finset.prod_le_prod₀ (fun _ _ =>
          Finset.sum_nonneg fun _ _ => zpow_nonneg (rad_pos ..).le _) fun j _ => ?_
        rw [exp_log (inv_pos.mpr (sub_pos.mpr (rad_lt_one e (hh j))))]
        exact bound j

theorem sum_le_geo {h} (hh : ∀ j, 0 < h j) (m : J → ℤ) (s : Finset (J → ℤ))
    {f : (J → ℤ) → ℝ} {c : ℝ}
    (hf : ∀ i, 0 < f i → 0 ≤ i + m ∧ f i ≤ exp (c - depth e h (i + m))) :
    ∑ i ∈ s, f i ≤ exp (c + geo e h) := by
  let t := s.filter (fun i => 0 < f i)
  rw [Real.exp_add]
  have hs : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
    unfold t
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun i _ => by split <;> simp_all only [not_lt, le_refl]
  refine hs.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geo e hh m t
    (fun i hi => (hf i (Finset.mem_filter.mp hi).2).1)) (exp_pos c).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [← exp_add]
    exact (hf i (Finset.mem_filter.mp hi).2).2

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
