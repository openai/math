module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Entry
public import OAI.NumberTheory.RankCircuits.LT.Arch.Spin

/-!
# A uniform interface for the three types
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

structure Shade (𝕜 : Type) [RCLike 𝕜] [MeasureSpace 𝕜] where
  profile : Knob → Profile
  α : GL2 𝕜 → ℂ
  glossy : Glossy α
  zero : ∀ {g}, g ∉ pos 𝕜 → α g = 0
  ne : ∀ {g}, g ∈ pos 𝕜 → α g ≠ 0
  χ : rots 𝕜 → ℂ
  conj_χ : ∀ k, conj (χ k) = (χ k)⁻¹
  left : ∀ (k : rots 𝕜) g, α ((k:GL2 𝕜)⁻¹ * g) = χ k * α g
  inv : ∀ g, α g⁻¹ = conj (α g)
  twist : ∀ g, α (snap g) = α g
  val : ℝ → ℝ
  pair : ∀ z t u, (α (tri z t u) + α (tri z t (-u))) / 2 = val t
  abel : ∀ h t,
    val t * shell 𝕜 (profile h) (2 * Real.cosh (t / dim 𝕜)) = h.curve t

namespace Shade

variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]

variable (s : Shade 𝕜)

lemma χ_one : s.χ 1 = 1 := by
  apply mul_right_cancel₀ (s.ne (one_mem _))
  rw [← s.left]; simp

lemma χ_mul (k l : rots 𝕜) : s.χ (k*l) = s.χ k * s.χ l := by
  apply mul_right_cancel₀ (s.ne (one_mem _))
  rw [← s.left, Subgroup.coe_mul, mul_inv_rev, mul_assoc, s.left, s.left]
  ring

lemma χ_inv (k : rots 𝕜) : s.χ k⁻¹ = (s.χ k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s.χ_mul, inv_mul_cancel, s.χ_one])

lemma χ_ne (k : rots 𝕜) : s.χ k ≠ 0 := by
  intro h
  simpa [s.χ_one, h] using s.χ_mul k k⁻¹

lemma left' (k : rots 𝕜) (g : GL2 𝕜) :
    s.α ((k:GL2 𝕜) * g) = (s.χ k)⁻¹ * s.α g := by
  simpa [s.χ_inv] using s.left k⁻¹ g

lemma right (g : GL2 𝕜) (k : rots 𝕜) :
    s.α (g * (k:GL2 𝕜)) = (s.χ k)⁻¹ * s.α g := by
  rw [← inv_inv (g * (k:GL2 𝕜)), s.inv, mul_inv_rev, s.left, map_mul, s.conj_χ,
    ← s.inv, inv_inv]

lemma continuous_χ : Continuous s.χ := by
  have e : s.χ = fun k : rots 𝕜 ↦ s.α ((k:GL2 𝕜)⁻¹ * 1) / s.α 1 :=
    funext fun k ↦ (eq_div_iff (s.ne (one_mem _))).mpr (s.left k 1).symm
  rw [e]
  exact (s.glossy.continuous.comp (by fun_prop)).div_const _

/-- Unscaled kernel in one type. -/
def kernel (h : Knob) : GL2 𝕜 → ℂ := recipe h (s.profile h) s.α

variable (h : Knob)

lemma kernel_glossy : Glossy (s.kernel h) := glossy_recipe _ _ s.glossy

@[fun_prop] lemma kernel_cont : Continuous (s.kernel h) := (s.kernel_glossy h).continuous

lemma kernel_zero {g : GL2 𝕜} (hg : g ∉ pos 𝕜) : s.kernel h g = 0 := by
  rw [kernel, recipe, s.zero hg, mul_zero]

lemma kernel_compact : HasCompactSupport (s.kernel h) := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (s.profile h).tail
  obtain ⟨d,hd⟩ := h.curve_compact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine HasCompactSupport.of_support_subset_isCompact (compact_slab r d) ?_
  intro g hg
  change s.kernel h g ≠ 0 at hg
  simp only [kernel, recipe, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or] at hg
  exact ⟨le_of_not_gt fun h' ↦ hg.1.2 (hr _ h'.le), hd _ (subset_tsupport _ hg.1.1)⟩

lemma kernel_left (k : rots 𝕜) (g : GL2 𝕜) :
    s.kernel h ((k:GL2 𝕜)⁻¹ * g) = s.χ k * s.kernel h g := by
  simp only [kernel, recipe, depth_mul, depth_orth (inv_mem k.2.1), zero_add,
    radial_orth_mul _ (inv_mem k.2.1), s.left]
  ring

lemma kernel_inv (g : GL2 𝕜) : s.kernel h g⁻¹ = conj (s.kernel h g) := by
  simp [kernel, recipe, depth_inv, radial_inv, s.inv, h.curve_even _]

lemma kernel_right (g : GL2 𝕜) (k : rots 𝕜) :
    s.kernel h (g * (k:GL2 𝕜)⁻¹) = s.χ k * s.kernel h g := by
  rw [← inv_inv (g * (k:GL2 𝕜)⁻¹), s.kernel_inv, mul_inv_rev]
  change conj (s.kernel h ((k⁻¹ : rots 𝕜).val⁻¹ * g⁻¹)) = _
  rw [s.kernel_left, map_mul, s.conj_χ, s.χ_inv, inv_inv, ← s.kernel_inv, inv_inv]

/-- Any bi-equivariant function respects the Gelfand involution. -/
lemma snap_eq {f : GL2 𝕜 → ℂ}
    (l : ∀ (k : rots 𝕜) g, f ((k:GL2 𝕜)⁻¹ * g) = s.χ k * f g)
    (r : ∀ (k : rots 𝕜) g, f (g * (k:GL2 𝕜)⁻¹) = s.χ k * f g)
    {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : f (snap g) = f g := by
  obtain ⟨a,ha,b,hb,e⟩ := kak hg (snap_pos hg) (radial_snap _).symm (depth_snap _).symm
  let x : rots 𝕜 := ⟨a,ha⟩
  let y : rots 𝕜 := ⟨b,hb⟩
  have m : (s.χ y)⁻¹ * (s.χ x)⁻¹ = 1 := by
    apply mul_right_cancel₀ (s.ne hg)
    rw [one_mul, mul_assoc, ← s.left', ← s.right, ← e, s.twist]
  have ee : snap g = (x⁻¹ : rots 𝕜).val⁻¹ * g * (y⁻¹ : rots 𝕜).val⁻¹ := by simp [x,y,e]
  rw [ee, r, l, s.χ_inv, s.χ_inv, ← mul_assoc, m, one_mul]

end Shade

def sphere : Shade ℂ where
  profile := Knob.complexEven
  α _ := 1
  glossy := glossy_const _
  zero h := (h (mem_pos_complex _)).elim
  ne _ := one_ne_zero
  χ _ := 1
  conj_χ _ := by simp
  left _ _ := by simp
  inv _ := by simp
  twist _ := rfl
  val _ := 1
  pair _ _ _ := by norm_num
  abel h t := by simpa [dim_complex] using h.abel_complexEven t

lemma onPos_eq {g : GL2 ℝ} (hg : g ∈ pos ℝ) (α) : onPos α g = α g :=
  ite_eq_left (pos_real.mp hg)

lemma onPos_zero {g : GL2 ℝ} (hg : g ∉ pos ℝ) (α) : onPos α g = 0 :=
  ite_eq_right (mt pos_real.mpr hg)

lemma onPos_left {α : GL2 ℝ → ℂ} {z : ℂ} {k : GL2 ℝ} (hk : k ∈ pos ℝ)
    {g : GL2 ℝ} (h : α (k*g) = z * α g) : onPos α (k*g) = z * onPos α g := by
  by_cases hg : g ∈ pos ℝ
  · rw [onPos_eq (mul_mem hk hg), onPos_eq hg, h]
  · have : k*g ∉ pos ℝ := fun hm ↦ hg (by simpa using mul_mem (inv_mem hk) hm)
    rw [onPos_zero this, onPos_zero hg, mul_zero]

lemma onPos_inv {α : GL2 ℝ → ℂ} {g : GL2 ℝ}
    (h : g ∈ pos ℝ → α g⁻¹ = conj (α g)) :
    onPos α g⁻¹ = conj (onPos α g) := by
  by_cases hg : g ∈ pos ℝ
  · rw [onPos_eq (inv_mem hg), onPos_eq hg, h hg]
  · have : g⁻¹ ∉ pos ℝ := by simpa
    rw [onPos_zero this, onPos_zero hg, map_zero]

def day : Shade ℝ where
  profile := Knob.realEven
  α := onPos (fun _ ↦ 1)
  glossy := glossy_onPos (glossy_const _)
  zero h := onPos_zero h _
  ne h := by rw [onPos_eq h]; simp
  χ _ := 1
  conj_χ _ := by simp
  left k _ := onPos_left (inv_mem k.2.2) (by simp)
  inv _ := onPos_inv fun _ ↦ by simp
  twist _ := by simp [onPos, det_snap]
  val _ := 1
  pair _ _ _ := by rw [onPos_eq (tri_pos ..), onPos_eq (tri_pos ..)]; norm_num
  abel h t := by simpa [dim_real] using h.abel_realEven t

def night : Shade ℝ where
  profile := Knob.realOdd
  α := onPos spin
  glossy := glossy_onPos glossy_spin
  zero h := onPos_zero h _
  ne h := by rw [onPos_eq h]; exact spin_ne h
  χ k := (letter k)⁻¹
  conj_χ k := by rw [map_inv₀, letter_conj k.2]
  left k _ := onPos_left (inv_mem k.2.2) (by rw [spin_left _ (inv_mem k.2), letter_inv k.2])
  inv _ := onPos_inv spin_inv
  twist _ := by simp [onPos, det_snap, spin_snap]
  val t := 2 * Real.cosh (t/2)
  pair _ _ _ := by
    rw [onPos_eq (tri_pos ..), onPos_eq (tri_pos ..), spin_tri_pair]
    push_cast
    rfl
  abel h t := by simpa [dim_real] using h.abel_realOdd t

@[simp] lemma sphere_χ (k) : sphere.χ k = 1 := rfl
@[simp] lemma day_χ (k) : day.χ k = 1 := rfl
lemma night_χ (k) : night.χ k = (letter k)⁻¹ := rfl
lemma night_minus : night.χ minus = -1 := by simp [night_χ, letter_minus]

end Arch
end OAI.NumberTheory.RankCircuits.LT
