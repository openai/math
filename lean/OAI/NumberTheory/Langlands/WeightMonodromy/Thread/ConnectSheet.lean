module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ThreadConnect
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.BlendOps
import OAI.NumberTheory.Langlands.Tensor.Diag

/-! # Connector sewing and convexity -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Analysis.Langlands

open Bose Tensor

section General

variable {I J K : Type} [Field K]

public lemma pt_axis_add (x y : ℝ) :
    pt x 0 + pt y 0 = pt (x+y) 0 := by apply WithLp.ofLp_injective; simp [pt]

public lemma pt_axis_smul (c x : ℝ) :
    c • pt x 0 = pt (c*x) 0 := by apply WithLp.ofLp_injective; simp [pt]

public lemma pt_axis_norm (x : ℝ) : ‖pt x 0‖ = |x| := by
  rw [norm_eq_sqrt_real_inner, inner_pt]
  simp [←sq, Real.sqrt_sq_eq_abs]

variable [Fintype I]

public lemma blend_connect
    {a b : ℝ} {x₁ x₂ x₃ y₁ y₂ y₃ : Sheet Space (I → K)}
    (hx : Sheet.Blend a b x₁ x₂ x₃)
    (hy : Sheet.Blend a b y₁ y₂ y₃) (r s : ℝ) :
    Sheet.Blend a b (connect r x₁ y₁) (connect s x₂ y₂) (connect (a*r+b*s) x₃ y₃) :=
  hx.zipWith (hy.place _ _ _ (by intros; rw [smul_add,smul_add,pt_axis_smul,pt_axis_smul,add_add_add_comm,pt_axis_add])) _

public lemma shift_connect_left (x y : Sheet Space (I → K)) (r c : ℝ) :
    connect r (x.shift c) y = (connect r x y).shift c := Sheet.zipWith_shift_left ..

public lemma shift_connect_right (x y : Sheet Space (I → K)) (r c : ℝ) :
    connect r x (y.shift c) = (connect r x y).shift c := by
  rw [connect, Sheet.place_shift, Sheet.zipWith_shift_right]; rfl

public lemma dot_label (x : Sheet Space (I → K)) (z : Space) :
    x.zipWith (label z id) dotProduct = x.pack (.single z) := by
  induction x using Sheet.inductionOn
  rw [label, Sheet.zipWith_mk, Sheet.pack_mk]
  congr 1
  funext ij
  classical
  simp [dotProduct]

public lemma connect_label (r : ℝ) (x : Sheet Space (I → K)) :
    connect r x (label 0 id) = x.pack (.single (pt r 0)) := by
  rw [connect, label, Sheet.place_single, add_zero]
  exact dot_label ..

public lemma roll_connect (r : ℝ) (x y : Sheet Space (I → K)) :
    connect r x y = (connect (-r) y x).place (pt r 0 + ·) := by
  have : (fun z => pt r 0 + (pt (-r) 0 + z)) = id := funext fun z => by
    rw [←add_assoc, pt_axis_add, add_neg_cancel]; exact zero_add _
  rw [connect, connect, Sheet.place_zipWith, Sheet.place_place, this, Sheet.place_id, Sheet.zipWith_comm]
  exact Sheet.zipWith_congr _ _ (fun _ _ _ _ => dotProduct_comm ..)

open Matrix in
public lemma connect_map [Fintype J] (r : ℝ) (x : Sheet Space (I → K)) (y : Sheet Space (J → K))
    (M : Matrix J I K) :
    connect r (x.map M.mulVec) y = connect r x (y.map Mᵀ.mulVec) := by
  rw [connect, connect, Sheet.place_map, Sheet.zipWith_map_left, Sheet.zipWith_map_right]
  exact Sheet.zipWith_congr _ _ (fun _ _ _ _ => by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm])

end General

section Cost

variable {K I : Type} [Field K] [SheetAPI] [Fintype I]
variable {p : Price Space K} {τ} (hp : p.MetricLaw τ) (hz : τ.side = 0)
include hp hz

public lemma cost_roll_connect (r : ℝ) (x y : Sheet Space (I → K)) :
    p.cost (connect r x y) = p.cost (connect (-r) y x) := by
  rw [roll_connect]
  exact hp.sheet.translate hz (Price.flatGap_dist hp.gap_eq) ..

public lemma cost_sew (r s : ℝ) (x y : Sheet Space (I → K)) :
    p.cost (connect (r+s) x y) ≤
      p.cost (connect r x (label 0 id)) + p.cost (connect s (label 0 id) y) := by
  rw [connect_label, ←hp.sheet.translate hz (Price.flatGap_dist hp.gap_eq)
    (connect s _ y) (pt r 0)]
  have : (connect s (label 0 id) y).place (pt r 0 + ·) =
      (y.place (pt (r+s) 0 + ·)).pack (.single (pt r 0)) := by
    rw [connect, Sheet.place_zipWith, Sheet.place_place, label, Sheet.place_single,
      add_zero, Sheet.zipWith_comm, ←dot_label]
    simp only [←add_assoc, pt_axis_add]
    exact Sheet.zipWith_congr _ _ (fun _ _ _ _ => dotProduct_comm ..)
  rw [this]
  simpa only [finsum_eq_sum_of_fintype] using! hp.sheet.pack_contract hz x
    (y.place (pt (r+s) 0 + ·)) (.single (pt r 0)) (fun _ _ _ _ => Set.toFinite _)

public lemma cost_convex (x y : Sheet Space (I → K)) (r s : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    p.cost (connect (a*r+b*s) x y) ≤
      a * p.cost (connect r x y) + b * p.cost (connect s x y) :=
  hp.sheet.blend hz (Price.flatGap_dist hp.gap_eq) ha hb hs
    (blend_connect (.refl hs x) (.refl hs y) r s)

open Classical in
public lemma cost_origin [Nonempty I] (r : ℝ) :
    p.cost (connect (I := I) r (label 0 id) (label 0 id)) = ↑(|r| * logCard I) := by
  rw [connect_label, label, Sheet.pack_mk, hp.sheet.cost_mk]
  let s : Finset Space := {0, pt r 0}
  have hs : s.Nonempty := Finset.insert_nonempty ..
  trans p.total (.zero (.diag s hs)) (fun _ : I => 1)
  · symm
    apply hp.sheet.pad (fun i => (i,i)) _ (fun _ _ => (zero_add _).symm)
    constructor
    · intro x i j
      simp [s, or_imp]
    · simp
    · rintro ⟨i,j⟩ hij
      exact ite_eq_right (fun h => hij ⟨i, Prod.ext rfl h.symm⟩)
  rw [hp.sheet.raw, hp.diag_one, wExtend_coe, hz, add_zero]
  have : p.width τ s = |r| := by
    convert (hp.gap_eq 0 (pt r 0)).trans (by rw [dist_zero_left, pt_axis_norm]) using 1
    unfold Price.gap
    congr 1
    ext; simp [s]
  rw [this]; rfl

end Cost

open Filter Topology

private lemma slope (f : ℝ → EReal)
    (hc : ∀ r s a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      f (a*r+b*s) ≤ a * f r + b * f s)
    (r s d C : ℝ) (hf : ∀ t, f (r+t) ≤ ↑(C+|t| * d)) :
    f s ≤ f r + ↑(|s-r| * d) := by
  rw [← EReal.sub_le_iff_le_add (.inl (by simp [-EReal.coe_mul])) (.inl (by simp [-EReal.coe_mul])), ← EReal.le_of_forall_lt_iff_le]
  intro R hR
  rw [EReal.sub_le_iff_le_add (.inl (by simp [-EReal.coe_mul])) (.inl (by simp [-EReal.coe_mul])), ← EReal.coe_add]
  let g (b : ℝ) := (1-b)*R + (b*C+|s-r| * d)
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (R+|s-r| * d)) := by
    rw [show R + |s-r| * d = g 0 by simp [g]]
    exact (show Continuous g by fun_prop).continuousWithinAt
  apply ge_of_tendsto (EReal.tendsto_coe.mpr ht)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with b hb
  have ha := sub_nonneg.mpr hb.2
  let t := (s-r)/b
  have he : b*t = s-r := mul_div_cancel₀ _ hb.1.ne'
  have h := hc r (r+t) _ _ ha hb.1.le (sub_add_cancel ..)
  rw [show (1-b)*r + b*(r+t) = s by linarith] at h
  apply h.trans
  have : g b = (1-b)*R + b*(C+|t| * d) := by
    unfold g
    rw [← he, abs_mul, abs_of_pos hb.1]; ring
  rw [this, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hR.le (by simpa [-EReal.coe_sub] using ha))
    (mul_le_mul_of_nonneg_left (hf _) (by simpa using hb.1.le))

variable {K I : Type} [Field K] [SheetAPI] [Fintype I]
variable {p : Price Space K} {τ} (hp : p.MetricLaw τ)
include hp

public lemma cost_dead (x : Sheet Space K) (h : ∀ k ∈ x.values, k = 0) :
    p.cost x = ⊥ :=
  (hp.sheet.bot_iff _ _).mpr (funext fun i => h _ ⟨i,rfl⟩)

public lemma cost_move_finite (hz : τ.side = 0) {α β : Type} [Finite α] [Finite β]
    (r s : ℝ)
    (a : SFormat Space α) (v : α → I → K)
    (b : SFormat Space β) (w : β → I → K) :
    p.cost (connect s (.mk a v) (.mk b w)) ≤
      p.cost (connect r (.mk a v) (.mk b w)) + ↑(|s-r| * logCard I) := by
  cases isEmpty_or_nonempty I
  · rw [cost_dead hp]
    · exact bot_le
    rw [connect, Sheet.values_zipWith]
    rintro _ ⟨_,_,_,_,rfl⟩
    simp [dotProduct]
  let o := label (K := K) (0 : Space) (id : I → I)
  let x := Sheet.mk a v
  let y := Sheet.mk b w
  obtain ⟨X,hX⟩ := EReal.exists_between_coe_real
    (show p.cost (connect r x o) < ⊤ by
      rw [connect_label, Sheet.pack_mk, hp.sheet.cost_mk, hp.sheet.finite]; exact wExtend_lt_top _)
  obtain ⟨Y,hY⟩ := EReal.exists_between_coe_real
    (show p.cost (connect 0 o y) < ⊤ by
      rw [cost_roll_connect hp hz, connect_label, Sheet.pack_mk, hp.sheet.cost_mk, hp.sheet.finite]
      exact wExtend_lt_top _)
  apply slope (fun t => p.cost (connect t x y))
    (fun _ _ _ _ => cost_convex hp hz _ _ _ _) r s _ (X+Y)
  intro t
  apply (cost_sew hp hz r t x y).trans
  have h := cost_sew hp hz t 0 o y
  rw [add_zero,cost_origin hp hz] at h
  rw [add_right_comm, add_assoc, EReal.coe_add, EReal.coe_add]
  exact add_le_add hX.1.le (h.trans (add_le_add le_rfl hY.1.le))

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
