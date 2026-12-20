module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Matrices

/-!
# Iwasawa coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]

/-- exp(unit) in normalized coordinates. -/
def ray (𝕜 : Type) [RCLike 𝕜] (x : ℝ) : 𝕜ˣ :=
  Units.mk0 (Real.exp (x / dim 𝕜) : 𝕜) (by simp)

lemma val_ray (x : ℝ) : (ray 𝕜 x : 𝕜) = Real.exp (x / dim 𝕜) := rfl

lemma norm_ray (x : ℝ) : ‖(ray 𝕜 x : 𝕜)‖ = Real.exp (x / dim 𝕜) := by simp [val_ray]

lemma conj_ray (x : ℝ) : conj (ray 𝕜 x : 𝕜) = (ray 𝕜 x : 𝕜) := by simp [val_ray]

lemma ray_zero : ray 𝕜 0 = (1 : 𝕜ˣ) := Units.ext (by simp [val_ray])

lemma ray_add (x y : ℝ) : ray 𝕜 (x+y) = (ray 𝕜 x : 𝕜ˣ) * ray 𝕜 y :=
  Units.ext (by simp [val_ray, add_div, Real.exp_add])

lemma ray_neg (x : ℝ) : ray 𝕜 (-x) = (ray 𝕜 x : 𝕜ˣ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ray_add, neg_add_cancel, ray_zero])

lemma square_ray (x : ℝ) : IsSquare (ray 𝕜 x : 𝕜) :=
  ⟨ray 𝕜 (x/2), by rw [← Units.val_mul, ← ray_add, add_halves]⟩

lemma ray_continuous : Continuous (ray 𝕜) := by
  rw [Units.continuous_iff]
  constructor <;> simp only [Function.comp_def, ← ray_neg, val_ray] <;> fun_prop

attribute [local fun_prop] ray_continuous

/-- Positive-diagonal triangular coordinates: central log z, torus parameter t,
upper coordinate u. The two diagonal entries are `ray` at z ± t/2. -/
def tri (z t : ℝ) (u : 𝕜) : GL2 𝕜 :=
  scalar (ray 𝕜 (z-t/2)) * diagA (ray 𝕜 t) * upper u

lemma tri_a (z t : ℝ) (u : 𝕜) : (tri z t u).a = ray 𝕜 (z+t/2) := by
  simp [tri, ← Units.val_mul, ← ray_add, show z - t/2 + t = z + t/2 by ring]

lemma tri_b (z t : ℝ) (u : 𝕜) : (tri z t u).b = (ray 𝕜 (z+t/2) : 𝕜) * u := by
  simp [tri, ← Units.val_mul, ← ray_add, show z - t/2 + t = z + t/2 by ring]

lemma tri_c (z t : ℝ) (u : 𝕜) : (tri z t u).c = 0 := by simp [tri]

lemma tri_d (z t : ℝ) (u : 𝕜) : (tri z t u).d = ray 𝕜 (z-t/2) := by simp [tri]

lemma tri_zero : tri 0 0 (0 : 𝕜) = 1 := by simp [tri, ray_zero]

lemma tri_det (z t : ℝ) (u : 𝕜) : det (tri z t u) = ray 𝕜 (2*z) := by
  simp [tri, sq, ← ray_add]
  ring_nf

lemma tri_pos (z t : ℝ) (u : 𝕜) : tri z t u ∈ pos 𝕜 := by
  rw [pos_iff, tri_det]
  exact square_ray _

@[local fun_prop]
lemma tri_continuous : Continuous (fun p : (ℝ × ℝ) × 𝕜 ↦ tri p.1.1 p.1.2 p.2) := by
  unfold tri
  fun_prop

lemma upper_mul_tri (z t : ℝ) (u v : 𝕜) :
    upper v * tri z t u = tri z t ((ray 𝕜 (-t) : 𝕜) * v + u) := by
  ext <;> simp [tri_a, tri_b, tri_c, tri_d]
  rw [mul_add, ← mul_assoc, ← Units.val_mul, ← ray_add, show z+t/2 + -t = z - t/2 by ring]
  ring

lemma diagA_mul_tri (z t s : ℝ) (u : 𝕜) :
    diagA (ray 𝕜 s) * tri z t u = tri (z+s/2) (s+t) u := by
  unfold tri
  rw [← mul_assoc, ← mul_assoc, ← (scalar_commute _ _).eq, mul_assoc (scalar _) _ (diagA _),
    ← map_mul, ← ray_add]
  rw [show z+s/2-(s+t)/2=z-t/2 by ring]

lemma scalar_mul_tri (z t s : ℝ) (u : 𝕜) :
    scalar (ray 𝕜 s) * tri z t u = tri (s+z) t u := by
  unfold tri
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← ray_add, add_sub_assoc]

lemma tri_mul (z t s r : ℝ) (u v : 𝕜) :
    tri z t u * tri s r v = tri (z+s) (t+r) ((ray 𝕜 (-r) : 𝕜) * u + v) := by
  rw [tri, mul_assoc, upper_mul_tri, mul_assoc, diagA_mul_tri, scalar_mul_tri]
  rw [show z-t/2+(s+t/2)=z+s by ring]

lemma tri_inv (z t : ℝ) (u : 𝕜) :
    (tri z t u)⁻¹ = tri (-z) (-t) (-((ray 𝕜 t : 𝕜) * u)) :=
  (eq_inv_of_mul_eq_one_right (by simp [tri_mul, tri_zero])).symm

lemma depth_tri (z t : ℝ) (u : 𝕜) : depth (tri z t u) = z := by
  rw [depth, tri_det, norm_ray, Real.log_exp]
  have := (dim_pos 𝕜).ne'
  field_simp

def rowSize (g : GL2 𝕜) : ℝ := ‖g.c‖^2 + ‖g.d‖^2

lemma rowSize_pos (g : GL2 𝕜) : 0 < rowSize g := by
  by_cases hc : g.c = 0
  · have hd : g.d ≠ 0 := fun h ↦ (det g).ne_zero (by simp [val_det, hc, h])
    unfold rowSize
    positivity
  unfold rowSize
  positivity

lemma rowSize_tri (z t : ℝ) (u : 𝕜) :
    rowSize (tri z t u) = Real.exp ((2*z-t) / dim 𝕜) := by
  simp [rowSize, tri_c, tri_d, norm_ray, pow_two, ← Real.exp_add]
  ring

lemma gram_tri (z t : ℝ) (u : 𝕜) : gram (tri z t u) 0 1 = (ray 𝕜 (2*z) : 𝕜) * u := by
  simp [gram, Matrix.mul_apply, Fin.sum_univ_two, tri_b, tri_c, tri_d, conj_ray]
  rw [mul_right_comm, ← Units.val_mul, ← ray_add]
  ring_nf

lemma rowSize_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    rowSize (g*k) = rowSize g := by
  have h := congrArg (fun m ↦ m 1 1) (gram_mul_orth g hk)
  simp only [gram_11, RCLike.ofReal_inj] at h
  exact h

def coords (g : GL2 𝕜) : (ℝ × ℝ) × 𝕜 :=
  ((depth g, 2 * depth g - dim 𝕜 * Real.log (rowSize g)),
    gram g 0 1 / (ray 𝕜 (2 * depth g) : 𝕜))

lemma coords_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    coords (g*k) = coords g := by
  simp [coords, depth_mul, depth_orth hk, rowSize_mul_orth _ hk, gram_mul_orth _ hk]

lemma coords_tri (z t : ℝ) (u : 𝕜) :
    coords (tri z t u) = ((z,t),u) := by
  rw [coords, depth_tri, rowSize_tri, Real.log_exp,
    mul_div_cancel₀ _ (dim_pos 𝕜).ne', sub_sub_cancel, gram_tri]
  rw [mul_div_cancel_left₀ _ (ray 𝕜 _).ne_zero]

@[local fun_prop]
lemma continuous_coords : Continuous (coords (𝕜 := 𝕜)) := by
  unfold coords
  have : Continuous (rowSize (𝕜 := 𝕜)) := by unfold rowSize; fun_prop
  have := depth_continuous (𝕜 := 𝕜)
  have : Continuous (fun g : GL2 𝕜 ↦ gram g 0 1) := by unfold gram; fun_prop
  fun_prop (disch := first | exact fun g ↦ (rowSize_pos g).ne' | simp)

lemma gram_eq_of_coords {g h : GL2 𝕜} (e : coords g = coords h) : gram g = gram h := by
  simp only [coords, Prod.mk.injEq] at e
  obtain ⟨⟨ez,et⟩,eu⟩ := e
  rw [ez] at et eu
  have er := Real.log_injOn_pos (rowSize_pos g) (rowSize_pos h)
    (mul_left_cancel₀ (dim_pos 𝕜).ne' (sub_right_injective et))
  have e11 : gram g 1 1 = gram h 1 1 := by
    unfold rowSize at er
    rw [gram_11, gram_11, er]
  have e01 : gram g 0 1 = gram h 0 1 := div_left_inj' (ray 𝕜 _).ne_zero |>.mp eu
  have herm (a : GL2 𝕜) : (gram a).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self _
  have e10 : gram g 1 0 = gram h 1 0 := by
    rw [← (herm g).apply, ← (herm h).apply, e01]
  have ed : (gram g).det = (gram h).det := by
    rw [gram_det, gram_det, det_norm_eq, det_norm_eq, ez]
  rw [Matrix.det_fin_two, Matrix.det_fin_two, e11, e01, e10, sub_left_inj] at ed
  have hn : gram h 1 1 ≠ 0 := by
    rw [gram_11]
    exact_mod_cast (rowSize_pos h).ne'
  have e00 := mul_right_cancel₀ hn ed
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

def panel (g : GL2 𝕜) : GL2 𝕜 :=
  tri (coords g).1.1 (coords g).1.2 (coords g).2

lemma panel_tri (z t : ℝ) (u : 𝕜) : panel (tri z t u) = tri z t u := by
  simp [panel, coords_tri]

lemma panel_orth (g : GL2 𝕜) : (panel g)⁻¹ * g ∈ orth 𝕜 :=
  gram_eq_implies <| gram_eq_of_coords <| by rw [panel, coords_tri]

lemma panel_pos (g : GL2 𝕜) : panel g ∈ pos 𝕜 := tri_pos _ _ _

lemma panel_rots {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : (panel g)⁻¹ * g ∈ rots 𝕜 :=
  rots_iff.mpr ⟨panel_orth _, mul_mem (inv_mem (panel_pos _)) hg⟩

lemma exists_tri_rots {g : GL2 𝕜} (hg : g ∈ pos 𝕜) :
    ∃ z t u k, k ∈ rots 𝕜 ∧ g = tri z t u * k :=
  ⟨_, _, _, _, panel_rots hg, (mul_inv_cancel_left (panel g) g).symm⟩

@[local fun_prop]
lemma continuous_panel : Continuous (panel (𝕜 := 𝕜)) :=
  tri_continuous.comp continuous_coords

def hall (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) where
  carrier := {g | ∃ z t u, g = tri z t u}
  one_mem' := ⟨_, _, _, tri_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨z,t,u,rfl⟩ ⟨z',t',u',rfl⟩
    exact ⟨_, _, _, tri_mul ..⟩
  inv_mem' := by
    rintro _ ⟨z,t,u,rfl⟩
    exact ⟨_, _, _, tri_inv ..⟩

def hallHomeo : ((ℝ × ℝ) × 𝕜) ≃ₜ hall 𝕜 where
  toFun x := ⟨tri x.1.1 x.1.2 x.2, _, _, _, rfl⟩
  invFun x := coords x
  continuous_toFun := tri_continuous.subtype_mk _
  continuous_invFun := continuous_coords.comp continuous_subtype_val
  left_inv x := coords_tri ..
  right_inv := by
    rintro ⟨_,z,t,u,rfl⟩
    exact Subtype.ext (panel_tri ..)

instance : LocallyCompactSpace (hall 𝕜) :=
  hallHomeo.locallyCompactSpace_iff.mp inferInstance

lemma hall_pos : hall 𝕜 ≤ pos 𝕜 := by
  rintro _ ⟨z,t,u,rfl⟩
  exact tri_pos ..

/-- Inverse on K so left-translation in the coordinates
corresponds to a pair of translations on the ambient group. -/
def stage : (hall 𝕜 × rots 𝕜) ≃ₜ pos 𝕜 where
  toFun p := ⟨p.1 * ((p.2 : GL2 𝕜)⁻¹),
    mul_mem (hall_pos p.1.2) (inv_mem p.2.2.2)⟩
  invFun g := (⟨panel g, _, _, _, rfl⟩, ⟨_, inv_mem (panel_rots g.2)⟩)
  left_inv := by
    rintro ⟨⟨_,z,t,u,rfl⟩, ⟨k,hk⟩⟩
    have e : panel (tri z t u * k⁻¹) = tri z t u := by
      simp [panel, coords_mul_orth _ (inv_mem hk.1), coords_tri]
    refine Prod.ext (Subtype.ext e) (Subtype.ext ?_)
    change ((panel (tri z t u * k⁻¹))⁻¹ * (tri z t u * k⁻¹))⁻¹ = k
    rw [e, inv_mul_cancel_left, inv_inv]
  right_inv g := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma radial_tri (z t : ℝ) (u : 𝕜) :
    radial (tri z t u) = 2 * Real.cosh (t / dim 𝕜) + Real.exp (t / dim 𝕜) * ‖u‖ ^ 2 := by
  simp only [radial, tri_a, tri_b, tri_c, tri_d, norm_zero, tri_det, norm_mul, norm_ray, mul_pow]
  have ea : Real.exp ((z+t/2) / dim 𝕜) ^ 2 =
      Real.exp (2*z / dim 𝕜) * Real.exp (t / dim 𝕜) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have ed : Real.exp ((z-t/2) / dim 𝕜) ^ 2 =
      Real.exp (2*z / dim 𝕜) * Real.exp (-(t / dim 𝕜)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [ea, ed, Real.cosh_eq, div_eq_iff (Real.exp_ne_zero _)]
  ring

lemma radial_tri_ray (z t : ℝ) (u : 𝕜) :
    radial (tri z t ((ray 𝕜 (-(t/2)) : 𝕜) * u)) =
      2 * Real.cosh (t / dim 𝕜) + ‖u‖ ^ 2 := by
  rw [radial_tri, norm_mul, mul_pow, norm_ray, ← mul_assoc, sq (Real.exp (-(t/2) / dim 𝕜)),
    ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp

end Arch
end OAI.NumberTheory.RankCircuits.LT
