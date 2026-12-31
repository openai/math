module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import Mathlib.Algebra.Module.Basic
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Heating in flat directions

Paper 4 `heat:two` (successive temperature changes). A flat chart gives
a family of compatible directions. Allowing zero-speed coordinates,
we prove sublinearity of Busemann functions on the chart and the
quantitative defect estimates comparing joint and successive heat.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Flat chart with vector space of coordinates (possibly redundant). -/
structure HeatPlane (X V : Type*) [MetricSpace X] [Zero X] [AddCommGroup V] [Module ℝ V] where
  pt : V → X
  dot : V → V → ℝ
  pt_zero : pt 0 = 0
  dot_comm (u v : V) : dot u v = dot v u
  dot_add (u v w : V) : dot u (v + w) = dot u v + dot u w
  dot_smul (u : V) (t : ℝ) (v : V) : dot u (t • v) = t * dot u v
  sq (u v : V) : dist (pt u) (pt v) ^ 2 = dot (u - v) (u - v)

namespace HeatPlane

open _root_.Filter

variable {X V : Type*} [MetricSpace X] [Zero X] [AddCommGroup V] [Module ℝ V]
variable (P : HeatPlane X V) (u v : V) {t : ℝ}

/-- Direction given by a vector in the chart. -/
def dir : Tits X :=
  Classical.epsilon fun ξ => ∀ t : ℝ, 0 ≤ t → ξ.ray 0 t = P.pt (t • u)


attribute [simp] pt_zero dot_add dot_smul

@[simp] lemma add_dot (w : V) : P.dot (u + v) w = P.dot u w + P.dot v w := by
  rw [dot_comm, dot_add, P.dot_comm w, P.dot_comm w]

@[simp] lemma smul_dot (t : ℝ) : P.dot (t • u) v = t * P.dot u v := by
  rw [dot_comm, dot_smul, dot_comm]

@[simp] lemma dot_zero : P.dot u 0 = 0 := by simpa using P.dot_smul u 0 0
@[simp] lemma zero_dot : P.dot 0 u = 0 := by rw [dot_comm, dot_zero]
@[simp] lemma dot_neg : P.dot u (-v) = -P.dot u v := by simpa using P.dot_smul u (-1) v
@[simp] lemma neg_dot : P.dot (-u) v = -P.dot u v := by rw [dot_comm, dot_neg, dot_comm]
@[simp] lemma dot_sub (w : V) : P.dot u (v - w) = P.dot u v - P.dot u w := by
  simp [sub_eq_add_neg]
@[simp] lemma sub_dot (w : V) : P.dot (u - v) w = P.dot u w - P.dot v w := by
  simp [sub_eq_add_neg]

lemma dot_nonneg : 0 ≤ P.dot u u := by
  simpa only [sub_zero] using (sq_nonneg _).trans (P.sq u 0).le


variable [CAT0 X]

lemma interp_pt (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (P.pt u) (P.pt v) t = P.pt ((1 - t) • u + t • v) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ((dist_interp_sq_le _ _ _ ht ht').trans ?_) (sq_nonneg _)
  simp only [P.sq, dot_add, add_dot, smul_dot, dot_smul, dot_sub, sub_dot]
  exact le_of_eq (by ring)

variable [CompleteSpace X]

lemma ray_zero (ht : 0 ≤ t) : (P.dir u).ray 0 t = P.pt (t • u) := by
  have hr : IsGeoRay (fun t : ℝ => P.pt (t • u)) := by
    intro s t _ _
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow, sq_abs, sq, sq, ← sub_smul, zero_smul, one_smul, sub_zero, dot_smul, smul_dot]
    ring
  have : ∃ ξ : Tits X, ∀ s : ℝ, 0 ≤ s → ξ.ray 0 s = P.pt (s • u) :=
    ⟨titsEnd _, fun s hs => by simpa using hr.titsEnd_ray hs⟩
  exact Classical.epsilon_spec this t ht

@[simp] lemma dir_zero : P.dir 0 = 0 :=
  Tits.unique 0 fun _ ht => by simp [P.ray_zero _ ht]

lemma dist_dir_sq :
    dist (P.dir u) (P.dir v) ^ 2 = P.dot (u - v) (u - v) := by
  apply tendsto_nhds_unique ((Tits.tendsto_ratio _ _ 0 0).pow 2)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [div_pow, ray_zero _ _ ht.le, ray_zero _ _ ht.le, sq, ← smul_sub, dot_smul, smul_dot]
  field_simp


lemma speed_sq : dist (P.dir u) 0 ^ 2 = P.dot u u := by simpa using P.dist_dir_sq u 0

lemma pairing_dir : pairing (P.dir u) (P.dir v) = P.dot u v := by
  rw [pairing, speed_sq, speed_sq, dist_dir_sq, dot_sub, sub_dot, sub_dot, P.dot_comm v u]
  ring

lemma dir_smul (ht : 0 ≤ t) : P.dir (t • u) = dilate t (P.dir u) := by
  apply Tits.unique 0
  intro s hs
  rw [Tits.dilate_ray _ _ _ ht, ray_zero _ _ hs, ray_zero _ _ (by positivity)]
  rw [smul_smul, mul_comm]

variable (x : X)

local notation:max "H" v:max => Tits.busemann (dir P v) 0
local notation:max "F" v:max => Tits.ray (dir P v)

lemma smul (ht : 0 ≤ t) : H (t • u) x = t * H u x := by
  rw [P.dir_smul u ht, Tits.dilate_busemann _ _ _ ht]

lemma self (ht : 0 ≤ t) : H u (F u x t) = H u x - t * P.dot u u := by
  rw [Tits.busemann_ray' _ _ _ ht, P.speed_sq]

lemma decrease (ht : 0 ≤ t) : H u (F v x t) ≤ H u x - t * P.dot u v := by
  have := (P.dir u).busemann_ray_le (P.dir v) x ht
  rw [pairing_dir] at this
  rw [← (P.dir u).busemann_add 0 x]
  linarith


lemma subadd : H (u + v) x ≤ H u x + H v x := by
  let m := (1 / 2 : ℝ) • (u + v)
  suffices H m x ≤ (H u x + H v x) / 2 by
    rw [P.smul _ _ (by norm_num)] at this
    linarith
  apply le_of_tendsto_of_tendsto (Tits.tendsto_Q ..)
    (((Tits.tendsto_Q ..).add (Tits.tendsto_Q ..)).div_const _)
  filter_upwards [eventually_gt_atTop 0] with s hs
  have ih := dist_interp_sq_le (P.pt (s • u)) (P.pt (s • v)) x (show 0 ≤ 1 / 2 by norm_num)
    (by norm_num)
  rw [interp_pt _ _ _ (by norm_num) (by norm_num), show _ + _ = s • m by
        dsimp [m]; rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add, ← smul_add, smul_comm],
      P.sq, ← smul_sub, smul_dot, dot_smul, dot_sub, sub_dot, sub_dot] at ih
  simp only [Tits.Q, speed_sq, ray_zero _ _ hs.le]
  field_simp
  dsimp [m] at *
  rw [dot_smul, smul_dot, dot_add, add_dot, add_dot]
  simp only [dist_comm x]
  linarith


lemma busemann_pt : H u (P.pt v) = -P.dot u v := by
  have le (w : V) : H w (P.pt v) ≤ -P.dot w v := by
    simpa [P.ray_zero v zero_le_one] using P.decrease w v 0 zero_le_one
  have := P.subadd u (-u) (P.pt v)
  rw [add_neg_cancel, dir_zero, Tits.zero_busemann] at this
  have h := le (-u)
  rw [neg_dot] at h
  linarith [le u]

lemma energy (z : X) (ht : 0 ≤ t) :
    dist (F u x t) z ^ 2 ≤ dist x z ^ 2 + t ^ 2 * P.dot u u + 2 * t * (H u z - H u x) := by
  have := (P.dir u).dist_ray_sq_le x z ht
  rw [speed_sq, ← Tits.busemann_sub _ 0] at this
  linarith

lemma ray_pt (ht : 0 ≤ t) : F u (P.pt v) t = P.pt (v + t • u) := by
  have h := P.energy u (P.pt v) (P.pt (v + t • u)) ht
  rw [busemann_pt, busemann_pt, P.sq, show v - (v + t • u) = -(t • u) by abel,
    neg_dot, dot_neg, dot_add, dot_smul, smul_dot, dot_smul] at h
  apply dist_eq_zero.mp; apply sq_eq_zero_iff.mp
  exact le_antisymm (h.trans (le_of_eq (by ring))) (sq_nonneg _)


/-- Successive vs joint heat in terms of the drop of H for the second direction
under heating in the first. -/
lemma two (ht : 0 ≤ t) :
    dist (F v (F u x t) t) (F (u + v) x t) ^ 2 ≤
      2 * t * (H v x - H v (F u x t) - t * P.dot u v) := by
  have h := P.energy v (F u x t) x ht
  rw [Tits.dist_ray_base _ _ ht, mul_pow, speed_sq] at h
  rw [dist_comm] at h ⊢
  apply (P.energy _ _ _ ht).trans
  have h₁ := P.decrease (u + v) u x ht
  have h₂ := P.decrease (u + v) v (F u x t) ht
  rw [add_dot, P.dot_comm v u] at h₁
  rw [add_dot] at h₂
  rw [dot_add, add_dot, add_dot, P.dot_comm v u]
  linear_combination h + 2 * t * h₁ + 2 * t * h₂

private lemma defect_energy (ht : 0 ≤ t) :
    H v x - H v (F u x t) - t * P.dot u v ≤ t / 2 * P.dot (v - u) (v - u) := by
  obtain rfl | ht := ht.eq_or_lt
  · simp
  have h := (sq_nonneg _).trans (P.energy v x (F u x t) ht.le)
  rw [dist_comm, Tits.dist_ray_base _ _ ht.le, mul_pow, speed_sq] at h
  rw [dot_sub, sub_dot, sub_dot, P.dot_comm v u]
  apply (mul_le_mul_iff_right₀ ht).mp
  linear_combination h / 2


private lemma defect_aux (ht : 0 ≤ t)
    {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * (H v x - H v (F u x t) - t * P.dot u v) ≤ H u x + H v x - H (u + v) x +
      t / 2 * P.dot (r • u + s • v - u) (r • u + s • v - u) := by
  have ha := P.subadd (r • u) (s • v) (F u x t)
  rw [smul _ _ _ hr, smul _ _ _ hs, P.self _ _ ht] at ha
  have hb := P.subadd ((1 - r) • u) ((1 - s) • v) x
  rw [smul _ _ _ (sub_nonneg.mpr hr'), smul _ _ _ (sub_nonneg.mpr hs')] at hb
  have hc := P.subadd (r • u + s • v) ((1 - r) • u + (1 - s) • v) x
  rw [show _ + (_ + _) = u + v by rw [add_add_add_comm, ← add_smul, ← add_smul]; simp] at hc
  have hd := P.defect_energy u (r • u + s • v) x ht
  rw [dot_add, dot_smul, dot_smul] at hd
  linear_combination ha + hb + hc + hd

/-- Bound that drop in terms of the subadditivity gap. -/
lemma defect (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * (H v x - H v (F u x t) - t * P.dot u v) ≤ H u x + H v x - H (u + v) x +
      t * s ^ 2 / 2 * min (P.dot (v - u) (v - u)) (P.dot v v) := by
  rcases min_choice (P.dot (v - u) (v - u)) (P.dot v v) with h | h <;> rw [h]
  · have := P.defect_aux u v x ht (sub_nonneg.mpr hs') (sub_le_self 1 hs) hs hs'
    rw [show (1 - s) • u + s • v - u = s • (v - u) by
          rw [smul_sub, sub_smul, one_smul]; abel, dot_smul, smul_dot] at this
    linarith
  · have := P.defect_aux u v x ht zero_le_one le_rfl hs hs'
    rw [one_smul, add_sub_cancel_left, dot_smul, smul_dot] at this
    linarith


lemma optimize {b J t D : ℝ} (hJ : 0 ≤ J)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s * b ≤ J + t * s ^ 2 / 2 * D) :
    b ≤ 2 * (J + √(t * J * D)) := by
  rcases le_or_gt b (2 * J) with hb | hb
  · linarith [Real.sqrt_nonneg (t * J * D)]
  have hb0 : 0 < b := by linarith
  have hD : b ≤ t * D := by linarith [h 1 zero_le_one le_rfl]
  have hd := hb0.trans_le hD
  have h' := h (b / (t * D)) (div_nonneg hb0.le hd.le) ((div_le_one hd).mpr hD)
  rw [show t * (b / (t * D)) ^ 2 / 2 * D = t * D * ((b / (t * D)) ^ 2 / 2) by ring] at h'
  generalize hd' : t * D = d at h'
  have hd0 := hd.trans_eq hd'
  field_simp at h'
  have : b / 2 ≤ √(t * J * D) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_right_comm, hd']
    nlinarith
  linarith

lemma decrease_bound (ht : 0 ≤ t) {J D : ℝ} (hJ : H u x + H v x - H (u + v) x ≤ J)
    (hD : min (P.dot (v - u) (v - u)) (P.dot v v) ≤ D) :
    H v x - H v (F u x t) - t * P.dot u v ≤ 2 * (J + √(t * J * D)) :=
  optimize ((sub_nonneg.mpr (P.subadd ..)).trans hJ) fun _ hs hs' =>
    (P.defect u v x ht hs hs').trans
      (add_le_add hJ (mul_le_mul_of_nonneg_left hD (by positivity)))


lemma decrease_eq (ht : 0 ≤ t) (h : H (u + v) x = H u x + H v x) :
    H v (F u x t) = H v x - t * P.dot u v := by
  apply le_antisymm
  · rw [P.dot_comm]
    exact P.decrease _ _ _ ht
  · have h' := P.decrease_bound u v x ht (J := 0) (by rw [h, sub_self]) le_rfl
    simp only [mul_zero, zero_mul, Real.sqrt_zero, add_zero] at h'
    linarith

lemma two_eq (ht : 0 ≤ t) (h : H (u + v) x = H u x + H v x) :
    F v (F u x t) t = F (u + v) x t := by
  apply dist_eq_zero.mp; apply sq_eq_zero_iff.mp; apply le_antisymm _ (sq_nonneg _)
  apply (P.two u v x ht).trans
  rw [P.decrease_eq u v x ht h]
  exact le_of_eq (by ring)

end HeatPlane

end OAI.NumberTheory.Langlands
