module

public import OAI.NumberTheory.ShaFiniteness.Initial.Tiles

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Filter Topology Real

def delta (n : ℕ) : ℝ := (n+2:ℝ)⁻¹

lemma delta_pos (n) : 0 < delta n := by unfold delta; positivity

lemma exp_delta_le (n) : exp (delta n) ≤ 2 := by
  rw [← le_log_iff_exp_le (by norm_num)]
  apply le_trans _ (one_sub_inv_le_log_of_pos (by norm_num))
  unfold delta
  have : (2:ℝ) ≤ n+2 := by simp
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)

lemma delta_lim : Tendsto delta atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def label (W : ℝ) (n : ℕ) (h : ℝ) : Stamp where
  a := exp (-h)
  b := exp (delta n + -h)
  pos := exp_pos _
  lt := exp_lt_exp.mpr (lt_add_of_pos_left _ (delta_pos n))
  b_le := by rw [exp_add]; gcongr; exact exp_delta_le n
  t := max W 1 * delta n ^ 2
  t_pos := mul_pos (lt_max_of_lt_right zero_lt_one) (pow_pos (delta_pos n) _)

lemma ell_label (W n h) : (label W n h).ell = delta n := by
  simp [Band.ell, label, ← exp_sub]

lemma width_label (W n h) : (label W n h).width = max W 1 * delta n ^ 3 := by
  rw [Stamp.width, ell_label]
  simp only [label]; ring

structure Fleet (M : Menu) (W : ℝ) where
  n : ℕ
  tag : Fin n → M
  apart : Pairwise (fun i j => (tag i).val.Apart (tag j).val)
  width : ∑ i, (tag i).val.width = W

variable {M : Menu} (hall : ∀ s, s ∈ M) (W : ℝ)

def needle : Filter M :=
  atTop.bind fun n => atTop.map fun h => ⟨label W n h,hall _⟩

theorem needle_lim {f : M → ℝ} {g : ℕ → ℝ} {x : ℝ} (h : Tendsto g atTop (𝓝 x))
    (k : ∀ n, Tendsto (fun y => f ⟨label W n y,hall _⟩) atTop (𝓝 (g n))) :
    Tendsto f (needle hall W) (𝓝 x) := by
  intro s hs
  change ∀ᶠ n in atTop, ∀ᶠ y in atTop, f ⟨label W n y,hall _⟩ ∈ s
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hs)] with n hn
  exact (k n).eventually hn

lemma needle_width : Tendsto (fun s : M => s.val.width) (needle hall W) (𝓝 0) := by
  have h := (delta_lim.pow 3).const_mul (max W 1)
  rw [zero_pow (by decide),mul_zero] at h
  exact needle_lim hall W h (fun n => by simp_rw [width_label]; exact tendsto_const_nhds)

lemma needle_t : Tendsto (fun s : M => s.val.t) (needle hall W) (𝓝 0) := by
  have h := (delta_lim.pow 2).const_mul (max W 1)
  rw [zero_pow (by decide),mul_zero] at h
  exact needle_lim hall W h (fun _ => tendsto_const_nhds)

lemma needle_a : Tendsto (fun s : M => s.val.a) (needle hall W) (𝓝 0) :=
  needle_lim hall W tendsto_const_nhds (fun _ => tendsto_exp_neg_atTop_nhds_zero)

lemma needle_ratio : Tendsto (fun s : M => s.val.a / s.val.b) (needle hall W) (𝓝 1) := by
  have h := delta_lim.neg.rexp
  rw [neg_zero,exp_zero] at h
  refine needle_lim hall W h (fun n => ?_)
  simp only [label, ← exp_sub, show ∀ y, -y-(delta n+ -y) = -delta n by intro y;ring]
  exact tendsto_const_nhds

lemma needle_scaled :
    Tendsto (fun s : M => s.val.a / s.val.width) (needle hall W) (𝓝 0) := by
  refine needle_lim hall W tendsto_const_nhds (fun n => ?_)
  simp_rw [width_label]
  simpa [label] using tendsto_exp_neg_atTop_nhds_zero.div_const (max W 1 * delta n ^ 3)

lemma needle_t_sq :
    Tendsto (fun s : M => s.val.t ^ 2 / s.val.width) (needle hall W) (𝓝 0) := by
  have h := delta_lim.const_mul (max W 1)
  rw [mul_zero] at h
  refine needle_lim hall W h (fun n => ?_)
  simp_rw [width_label]
  have hm : 0 < max W 1 := lt_max_of_lt_right zero_lt_one
  have k : (max W 1 * delta n ^ 2)^2 / (max W 1 * delta n ^ 3) = max W 1 * delta n := by
    have := delta_pos n
    field_simp
  simp only [label,k]
  exact tendsto_const_nhds

theorem exists_fleet (hw : 1 ≤ W) {P : M → Prop} (h : ∀ᶠ s in needle hall W, P s) :
    ∃ F : Fleet M W, ∀ i, P (F.tag i) := by
  change ∀ᶠ n in atTop, ∀ᶠ h in atTop, P ⟨label W n h,hall _⟩ at h
  obtain ⟨n,hn⟩ := h.exists
  obtain ⟨x,hx⟩ := eventually_atTop.mp hn
  let g (i : Fin ((n+2)^3)) : M := ⟨label W n (x+i.val*delta n),hall _⟩
  have sep {i j} (hij : i < j) : (g j).val.b ≤ (g i).val.a := by
    have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    simp only [g,label,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h (delta_pos n).le]
  refine ⟨⟨_,g,?_,?_⟩,fun i => hx _ (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (delta_pos n).le))⟩
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h => Or.inr (sep h)) (fun h => Or.inl (sep h))
  · simp only [g,width_label,max_eq_left hw,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,delta]
    push_cast
    field_simp

end OAI.NumberTheory.ShaFiniteness.Area
