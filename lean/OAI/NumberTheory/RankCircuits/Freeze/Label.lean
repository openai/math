module

public import OAI.NumberTheory.RankCircuits.Freeze.Price

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC

scoped instance : SMul ℤˢ (Hy Z) := ⟨fun a x => ★(a • x)⟩
scoped instance : SMul ℤˢ (Hy Pt) := ⟨fun a x => ★(a • x)⟩
scoped instance : SMul ℕˢ (Hy Z) := ⟨fun a x => ★(a • x)⟩
scoped instance : SMul ℕˢ (Hy Pt) := ⟨fun a x => ★(a • x)⟩

variable (E : Env)

abbrev Dot := Fin E.r
abbrev Pixel := fixed (Dot E)

abbrev Ray := EuclideanSpace ℝ (Dot E)

def resolution (u : Job E) (c : ℕ) (y : Z) : Z :=
  (u.d / c) • y

@[internal] def resolve (c : ℕˢ) (y : Hy Z) : Hy Z :=
  ★[u := job E](resolution E u c y)

theorem resolve_zsmul (c : ℕˢ) (j : ℤˢ) (y : Hy Z) :
    resolve E c (j • y) = j • resolve E c y := by
  standardize; exact smul_comm ..

private theorem exists_lift (u : Job E) (v : Ray E) :
    ∃ y, pr y ∈ E.level u.d ∧
      dist (E.vec (u.d • pr y)) v ≤ (E.C : ℝ) := by
  obtain ⟨P,h,d⟩ := E.dense v
  obtain ⟨z,rfl⟩ := pr_surjective P
  refine ⟨Z.frac u.d z, ?_⟩
  change u.d • _ ∈ E.seed ∧ _
  rw [← map_nsmul, Z.nsmul_frac]
  exact ⟨h,d⟩

private def roundLift (u : Job E) (v : Ray E) : Z := (exists_lift E u v).choose

private theorem round_spec (u : Job E) (v : Ray E) :
    pr (roundLift E u v) ∈ E.level u.d ∧
      dist (E.vec (u.d • pr (roundLift E u v))) v ≤ (E.C : ℝ) :=
  (exists_lift E u v).choose_spec

@[no_expose] def seedLabel (u : Job E) (s : ℝ) (i : Dot E) : Z :=
  roundLift E u (EuclideanSpace.single i s)

theorem seedLabel_mem (u : Job E) (s : ℝ) (i : Dot E) :
    pr (seedLabel E u s i) ∈ E.level u.d := (round_spec ..).1

variable (l : Level)

@[internal] def labels : Pixel E ⟶ᵢ fixed Z :=
  ★[u := job E, s := ySpan E l](seedLabel E u s)

@[internal] def IsLabel (y : Hy Z) : Prop := ★[d := masterN E](pr y ∈ E.level d)

theorem labels_mem (i : Pixel E) : IsLabel E (labels E l i) := by
  standardize; exact seedLabel_mem ..

theorem IsLabel.zsmul (j : ℤˢ) {y : Hy Z} (h : IsLabel E y) :
    IsLabel E (j • y) := by standardize with h; rw [map_zsmul]; exact zsmul_mem h _

def burst (v : Dot E → ℤ) (y : Dot E → Z) := ∑ i, v i • y i

def shots (v : Dot E → ℤ) : ℝ := ∑ i, (v i : ℝ)^2

theorem seedLabel_dist (u : Job E) (s : ℝ) (v : Dot E → ℤ) :
    let y := burst E v (seedLabel E u s)
    let x : Ray E := WithLp.toLp 2 (fun i => (v i : ℝ))
    dist (E.vec (u.d • pr y)) (s • x) ≤ E.r * E.C * ‖x‖ := by
  intro y x
  have e : s • x = ∑ i, (v i : ℝ) • EuclideanSpace.single i s := by
    ext i
    simp [x, Pi.single_apply, mul_comm]
  simp only [e, y, burst, map_sum, Finset.smul_sum]
  rw [show E.r * E.C * ‖x‖ = ∑ _i : Dot E, ‖x‖ * E.C by simp [Dot]; ring]
  apply (dist_sum_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_zsmul, smul_comm, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, dist_smul₀]
  exact mul_le_mul (PiLp.norm_apply_le x i) (round_spec E u _).2 dist_nonneg (norm_nonneg _)

theorem seedLabel_height (u : Job E) {s : ℝ} (hs : E.r * (E.C : ℝ) ≤ s)
    (v : Dot E → ℤ) :
    let y := burst E v (seedLabel E u s)
    |E.height (u.d • pr y) - shots E v * s^2| ≤ 3 * (E.r * (E.C : ℝ)) * s * shots E v := by
  intro y
  let x : Ray E := WithLp.toLp 2 (fun i => (v i : ℝ))
  have e : shots E v = ‖x‖^2 := by simp [shots, EuclideanSpace.norm_sq_eq, x]
  let a := ‖E.vec (u.d • pr y)‖
  have s0 : 0 ≤ s := le_trans (by positivity) hs
  have h : |a - s * ‖x‖| ≤ E.r * (E.C : ℝ) * ‖x‖ := by
    rw [show s * ‖x‖ = ‖s • x‖ by simp [norm_smul, abs_of_nonneg s0]]
    apply (abs_norm_sub_norm_le ..).trans
    rw [← dist_eq_norm]; exact seedLabel_dist ..
  have ha : a + s * ‖x‖ ≤ 3 * s * ‖x‖ := by
    linarith [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
  rw [e, mul_comm _ (s^2), ← mul_pow, Base.height, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a + s * ‖x‖)]
  exact (mul_le_mul ha h (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem height_resolution (u : Job E) {c : ℕ} (hc : c ∣ u.d) (y : Z) :
    E.height (pr (resolution E u c y)) = E.height (u.d • pr y) / c^2 := by
  have cp : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hc u.d_pos)
  rw [eq_div_iff (pow_ne_zero _ cp.ne')]
  have e : u.d • pr y = c • pr (resolution E u c y) := by
    rw [resolution, map_nsmul, ← mul_smul, Nat.mul_div_cancel' hc]
  rw [e, Base.height, Base.height, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_eq_abs, abs_of_pos cp]
  ring

@[internal] def hburst (v : Pixel E ⟶ᵢ ℤˢ) : Hy Z :=
  ★[y := labels E l](burst E v y)

@[internal] def hshots (v : Pixel E ⟶ᵢ ℤˢ) : ℝˢ := ★(shots E v)

@[internal] def hvHeight (y : Hy Z) : ℝˢ := ★(E.height (pr y))

@[scoped trop_trigger hshots] theorem hshots_nonneg (v : Pixel E ⟶ᵢ ℤˢ) :
    0 ≤ hshots E v := by standardize; unfold shots; positivity

theorem labels_height {c : ℕˢ} (hc : c ∣ masterN E) (v : Pixel E ⟶ᵢ ℤˢ) :
    |hvHeight E (resolve E c (hburst E l v)) / pencilWidth -
      hshots E v * labelCost E l c| ≤ hshots E v * labelCost E l c / S := by
  let C := std (E.r * (E.C : ℝ))
  have hs : C ≤ ySpan E l := by unfold C; trop
  let h := ★[y := hburst E l v, d := masterN E](E.height (d • pr y)) -- ℝˢ
  have e : hvHeight E (resolve E c (hburst E l v)) = h / (c:ℝˢ)^2 := by
    standardize with hc; exact height_resolution E _ hc _
  have bound : |h - hshots E v * ySpan E l ^ 2| ≤
      3 * C * ySpan E l * hshots E v := by
    standardize with hs; exact seedLabel_height E _ hs _
  rw [e, labelCost, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← sub_div]
  unfold C at bound
  trop

theorem labels_height_single {c : ℕˢ} (hc : c ∣ masterN E) (i : Pixel E) (j : ℤˢ) :
    |hvHeight E (resolve E c (j • labels E l i)) / pencilWidth -
      (j:ℝˢ)^2 * labelCost E l c| ≤ (j:ℝˢ)^2 * labelCost E l c / S := by
  let v : Pixel E ⟶ᵢ ℤˢ := ★(Pi.single i j)
  have shot : hshots E v = (j:ℝˢ)^2 := by
    standardize; simp [shots, Pi.single_apply]
  have lab : hburst E l v = j • labels E l i := by
    standardize; simp [burst, Pi.single_apply]
  rw [← lab, ← shot]
  exact labels_height E l hc v

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
