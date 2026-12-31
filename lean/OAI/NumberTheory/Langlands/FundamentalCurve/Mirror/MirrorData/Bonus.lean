module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Payment
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Euler bonuses from adding more charges

* Adding horizontal charges of slope zero to graph Euler data.
* Internalizing vertical charges as evaluation against the first
  tilted degree.
* Homogeneity of the tilted Euler term in the second coordinate.
* Approximating off-diagonal terms by integer slopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open scoped NNReal
open Filter

variable {L V : Type} [CompleteLattice L] [Ranked L]

variable [CutOK L] (M : MirrorData L V)
variable {I J : Type} [Fintype I] [Fintype J]

theorem tilted_toReal (x : V) (s : I → ℝ≥0) (F : I → L) (W : L)
    (h : M.d x W ≠ ⊥) :
    (M.tilted x s F W).toReal = M.val x W + payment s F W := by
  rw [tilted_apply, ← M.val_eq h, ← EReal.coe_add, EReal.toReal_coe]

theorem tilted_union (x : V) (s : I → ℝ≥0) (F : I → L) (u : J → ℝ≥0) (G : J → L) :
    M.tilted x (Sum.elim s u) (Sum.elim F G) =
      M.tilted x s F + ∑ j, u j • Degree.cut (G j) := by
  simp [tilted, Fintype.sum_sum_type, add_assoc]

theorem tilted_add (x : V) (t u : I → ℝ≥0) (F : I → L) :
    M.tilted x (t+u) F = M.tilted x t F + ∑ i, u i • Degree.cut (F i) := by
  simp [tilted, add_smul, Finset.sum_add_distrib, add_assoc]

theorem tilted_extra (y : V) (s : I → ℝ≥0) (r : I → ℤ) (F : I → L)
    (u : J → ℝ≥0) (G : J → L) :
    M.tilted y (rear (Sum.elim s u) (Sum.elim r 0)) (Sum.elim F G) =
      M.tilted y (rear s r) F := by
  simp [tilted, Fintype.sum_sum_type, rear]

variable [AddCommGroup V]

theorem graphEuler_extra (x y : V) (s : I → ℝ≥0) (r : I → ℤ) (F : I → L)
    (u : J → ℝ≥0) (G : J → L) (hG : ∀ j, M.d y (G j) ≠ ⊥) :
    M.graphEuler x y (Sum.elim s u) (Sum.elim r 0) (Sum.elim F G) =
      M.graphEuler x y s r F + ∑ j, u j * (M.tilted y (rear s r) F (G j)).toReal := by
  simp [graphEuler, Fintype.sum_sum_type, tilted_toReal _ _ _ _ _ (hG _),
    mul_add, Finset.sum_add_distrib, payment, coe_rear, Finset.mul_sum]
  have cross :
      (∑ i, ∑ j, (s i : ℝ)*u j*(r i : ℝ)^2*rk (F i ⊓ G j)) =
      ∑ j, ∑ i, (u j : ℝ)*s i*(r i : ℝ)^2*rk (G j ⊓ F i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (s i : ℝ), inf_comm]
  rw [cross]
  simp only [mul_assoc]
  ring

theorem tiltedEuler_asymm (x y : V) (s t : I → ℝ≥0) (h : I → ℝ)
    (F : I → L) (hF : ∀ i, M.d x (F i) ≠ ⊥) :
    M.tiltedEuler x y s t h F =
      M.e x y +
      (∑ i, (s i * M.val y (F i) + t i * (M.tilted x s F (F i)).toReal -
        2*h i*M.cross x y (F i))) -
      ∑ i, ∑ j, h i*h j*rk (F i ⊓ F j) := by
  simp only [tiltedEuler, tilted_toReal _ _ _ _ _ (hF _), payment,
    mul_add, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]
  have cross :
      (∑ i, ∑ j, (s i : ℝ)*t j*rk (F i ⊓ F j)) =
      ∑ i, ∑ j, (s j : ℝ)*t i*rk (F i ⊓ F j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inf_comm]
  rw [cross]
  have flip (j i) : (s j : ℝ)*t i = (t i : ℝ)*s j := mul_comm ..
  simp only [flip, mul_assoc, ← Finset.mul_sum]
  ring

theorem tiltedEuler_add (x y : V) (s t u : I → ℝ≥0) (h : I → ℝ)
    (F : I → L) (hF : ∀ i, M.d x (F i) ≠ ⊥) :
    M.tiltedEuler x y s (t+u) h F = M.tiltedEuler x y s t h F +
      ∑ i, u i * (M.tilted x s F (F i)).toReal := by
  rw [tiltedEuler_asymm _ _ _ _ _ _ _ hF, tiltedEuler_asymm _ _ _ _ _ _ _ hF]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem Basic.tilted_scale {M : MirrorData L V} (hb : M.Basic) (y : V) (t : I → ℝ≥0)
    (F : I → L) (m : ℕ) (hm : 0 < m) :
    M.tilted (m • y) (fun i => m^2*t i) F = ((m : ℝ≥0)^2) • M.tilted y t F := by
  simp [tilted, hb.scale _ _ hm, smul_add, Finset.smul_sum, mul_smul]

omit [CutOK L] in
theorem tiltedEuler_scale (hb : M.Basic) (hq : M.QuadLaw)
    (x y : V) (s t : I → ℝ≥0) (h : I → ℝ) (F : I → L) (hF : ∀ i, M.regular (F i))
    (m : ℕ) (hm : 0 < m) :
    M.tiltedEuler x (m • y) s (fun i => m^2*t i) (fun i => m*h i) F =
      (m : ℝ)^2 * M.tiltedEuler x y s t h F := by
  rw [tiltedEuler, tiltedEuler, hb.e_scale _ _ _ hm, mul_add, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← natCast_zsmul, hq.val_zsmul (hF i), hq.cross_zsmul_right (hF i)]
    push_cast
    ring
  · rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring

omit [CutOK L] in
theorem tiltedEuler_continuous (x y : V) (s t : I → ℝ≥0) (F : I → L) :
    Continuous (fun h => M.tiltedEuler x y s t h F) := by
  unfold tiltedEuler
  fun_prop

private theorem trunc_nonneg (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) :
    ∃ k : ℤ, |s*k| ≤ |a| ∧ |s*k-a| ≤ s := by
  let k := ⌊a/s⌋
  have hk : 0 ≤ (k : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ha hs.le)
  have lo : s*k ≤ a := (le_div_iff₀' hs).mp (Int.floor_le _)
  have hi : a < s*(k+1) := (div_lt_iff₀' hs).mp (Int.lt_floor_add_one _)
  refine ⟨k, ?_, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  rwa [abs_of_nonneg (mul_nonneg hs.le hk), abs_of_nonneg ha]

private theorem trunc (s a : ℝ) (hs : 0 < s) :
    ∃ k : ℤ, |s*k| ≤ |a| ∧ |s*k-a| ≤ s := by
  rcases le_total 0 a with h|h
  · exact trunc_nonneg s a hs h
  obtain ⟨k,hk,hd⟩ := trunc_nonneg s (-a) hs (neg_nonneg.mpr h)
  rw [abs_neg] at hk
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, mul_neg, abs_neg, show -(s*k)-a = -(s*k - -a) by ring, abs_neg]
  exact ⟨hk,hd⟩

private theorem trunc_sq (s t h m : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : h^2 ≤ s*t) :
    ∃ k : ℤ, s*(k : ℝ)^2 ≤ m^2*t ∧ |-(s*k)-m*h| ≤ s := by
  rcases hs.eq_or_lt with he | hl
  · subst s
    have : h = 0 := by nlinarith
    exact ⟨0, by simp; positivity, by simp [this]⟩
  obtain ⟨k,hk,hd⟩ := trunc s (m*h) hl
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, mul_neg, neg_neg, neg_sq]
  refine ⟨(mul_le_mul_iff_right₀ hl).mp ?_,hd⟩
  linarith only [sq_le_sq.mpr hk, mul_le_mul_of_nonneg_left hp (sq_nonneg m)]

open scoped Topology

omit [Fintype I] in
theorem offdiag_approx (s t : I → ℝ≥0) (h : I → ℝ)
    (hp : ∀ i, h i ^ 2 ≤ (s i : ℝ)*t i) :
    ∃ g : ℕ → I → ℝ, Tendsto g atTop (𝓝 h) ∧
      ∀ m : ℕ, 0 < m → ∃ r : I → ℤ, rear s r ≤ (fun i => m^2*t i) ∧
        (fun i => -((s i : ℝ)*r i)) = (fun i => m*g m i) := by
  choose r hr hd using (fun (m : ℕ) i =>
    trunc_sq (s i) (t i) (h i) m (s i).2 (t i).2 (hp i))
  refine ⟨fun m i => -((s i : ℝ)*r m i)/m, ?_, ?_⟩
  · refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε he => ?_
    have : Tendsto (fun m : ℕ => (s i : ℝ)/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [this.eventually (gt_mem_nhds he), eventually_gt_atTop 0] with m hε hm
    refine lt_of_le_of_lt ?_ hε
    have mp : 0 < (m : ℝ) := by exact_mod_cast hm
    rw [Real.dist_eq, le_div_iff₀' mp, ← abs_of_pos mp, ← abs_mul]
    rw [abs_of_pos mp, mul_sub, mul_div_cancel₀ _ mp.ne']
    exact hd m i
  · intro m hm
    have mp : 0 < (m : ℝ) := by exact_mod_cast hm
    refine ⟨r m, fun i => ?_, funext (fun i => (mul_div_cancel₀ _ mp.ne').symm)⟩
    rw [← NNReal.coe_le_coe, coe_rear]
    push_cast
    exact hr m i

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
