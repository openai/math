module

public import OAI.NumberTheory.Transcendence.Arcs.Blocks
public import OAI.NumberTheory.Transcendence.Arcs.Conjugate
public import OAI.NumberTheory.Transcendence.Arcs.Pairing
public import OAI.NumberTheory.Transcendence.Shared.SL2

/-! # Acting on the horizontal and vertical period rows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix

variable {ι κ I : Type*}

namespace Blocks

variable (B : Blocks ι I)

/-- Componentwise action of SL₂ on the two period rows. -/
def rows (g : I → G) : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun x i := act (g (B.part i)) (x i)
  map_add' x y := funext fun i => map_add (act (g (B.part i))) (x i) (y i)
  map_smul' r x := funext fun i => map_smul (act (g (B.part i))) r (x i)
  invFun x i := act (g (B.part i))⁻¹ (x i)
  left_inv _ := funext fun _ => act_inv_act ..
  right_inv _ := funext fun _ => act_act_inv ..

@[simp]
lemma rows_apply (g : I → G) (x i) : B.rows g x i = act (g (B.part i)) (x i) := rfl

@[simp] lemma rows_symm (g : I → G) : (B.rows g).symm = B.rows g⁻¹ := LinearEquiv.ext fun _ => rfl

@[simp] lemma rows_one (x) : B.rows 1 x = x := by funext; simp

lemma rows_mul (g h : I → G) (x) : B.rows (g*h) x = B.rows g (B.rows h x) :=
  funext fun _ => act_mul_apply ..

@[fun_prop]
lemma continuous_rows_apply {X : Type*} [TopologicalSpace X] {g : X → I → G}
    {x : X → ι → ℂ} (hg : Continuous g) (hx : Continuous x) :
    Continuous fun y => B.rows (g y) (x y) := by
  apply continuous_pi; intro i
  simp only [rows_apply]
  fun_prop

lemma vx_rows (g : I → G) (x) : vx (B.rows g x) =
    B.scale (fun i => (g i 0 0 : ℂ)) (vx x) + B.scale (fun i => (g i 0 1 : ℂ)) (vy x) := by
  funext; simp [scale_apply, re_act]

lemma vy_rows (g : I → G) (x) : vy (B.rows g x) =
    B.scale (fun i => (g i 1 0 : ℂ)) (vx x) + B.scale (fun i => (g i 1 1 : ℂ)) (vy x) := by
  funext; simp [scale_apply, im_act]

lemma rows_scale (g : I → G) (c : I → ℝ) (x) :
    B.rows g (B.scale (fun i => (c i : ℂ)) x) = B.scale (fun i => (c i : ℂ)) (B.rows g x) := by
  funext; simp [scale_apply, ← Complex.real_smul]

lemma rows_cut (g : I → G) (c : Set I) (x) :
    B.rows g (B.cut c x) = B.cut c (B.rows g x) := by
  funext i; by_cases h : B.part i ∈ c <;> simp [h]

end Blocks

/-- Action of SL₂ on period rows. -/
def rowAct (g : G) : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) :=
  Blocks.rows (I := Unit) ⟨fun _ => ()⟩ (fun _ => g)

lemma Blocks.rows_const (B : Blocks ι I) (g : G) :
    B.rows (fun _ => g) = rowAct g := rfl

@[simp]
lemma rowAct_apply (g : G) (x : ι → ℂ) (i) : rowAct g x i = act g (x i) := rfl

@[simp] lemma rowAct_one (x : ι → ℂ) : rowAct 1 x = x := by funext; simp

@[simp] lemma rowAct_symm (g : G) : (rowAct (ι:=ι) g).symm = rowAct g⁻¹ :=
  LinearEquiv.ext fun _ => rfl

lemma rowAct_mul (g h : G) (x : ι → ℂ) : rowAct (g*h) x = rowAct g (rowAct h x) :=
  funext fun _ => act_mul_apply ..

@[fun_prop]
lemma continuous_rowAct_apply {X : Type*} [TopologicalSpace X] {g : X → G}
    {x : X → ι → ℂ} (hg : Continuous g) (hx : Continuous x) :
    Continuous fun y => rowAct (g y) (x y) := by unfold rowAct; fun_prop

lemma vx_rowAct (g : G) (x : ι → ℂ) :
    vx (rowAct g x) = (g 0 0 : ℂ) • vx x + (g 0 1 : ℂ) • vy x :=
  Blocks.vx_rows (I := Unit) ⟨fun _ => ()⟩ _ _

lemma vy_rowAct (g : G) (x : ι → ℂ) :
    vy (rowAct g x) = (g 1 0 : ℂ) • vx x + (g 1 1 : ℂ) • vy x :=
  Blocks.vy_rows (I := Unit) ⟨fun _ => ()⟩ _ _

lemma Blocks.atBlock_rows (B : Blocks ι I) (g : I → G) (x) (i : I) :
    B.atBlock i (B.rows g x) = rowAct (g i) (B.atBlock i x) := by
  funext j
  by_cases h : B.part j = i <;> simp [h]

@[simp]
lemma rowAct_rot (θ : ℝ) (x : ι → ℂ) :
    rowAct (rot θ) x = Complex.exp (θ * Complex.I) • x :=
  funext fun _ => act_rot ..

lemma rowAct_mv [Fintype κ] {A : Matrix ι κ ℂ} (h : barM A = A)
    (g : G) (x : κ → ℂ) : rowAct g (A *ᵥ x) = A *ᵥ rowAct g x := by
  rw [← vx_add_vy (rowAct g x), ← vx_add_vy (rowAct g (A *ᵥ x))]
  simp only [vx_rowAct, vy_rowAct, vx_mv h, vy_mv h, mulVec_smul, mulVec_add]

namespace RealSubspace

variable {V : Submodule ℂ (ι → ℂ)}

lemma barV_eq (h : RealSubspace V) : barV V = V := barV_eq_self fun _ hx => h hx

lemma vx_mem (h : RealSubspace V) {x} (hx : x ∈ V) : vx x ∈ V := Arcs.vx_mem h.barV_eq hx

lemma vy_mem (h : RealSubspace V) {x} (hx : x ∈ V) : vy x ∈ V := Arcs.vy_mem h.barV_eq hx

lemma mem_iff (h : RealSubspace V) {x} : x ∈ V ↔ vx x ∈ V ∧ vy x ∈ V :=
  ⟨fun hx => ⟨h.vx_mem hx, h.vy_mem hx⟩, fun hx => by
    rw [← vx_add_vy x]
    exact V.add_mem hx.1 (V.smul_mem _ hx.2)⟩

lemma row_mem (h : RealSubspace V) (g : G) {x} (hx : x ∈ V) : rowAct g x ∈ V := by
  rw [h.mem_iff, vx_rowAct, vy_rowAct]
  constructor <;> exact V.add_mem (V.smul_mem _ (h.vx_mem hx)) (V.smul_mem _ (h.vy_mem hx))

end RealSubspace

variable [Fintype ι]

lemma norm_rowAct_le (g : G) (x : ι → ℂ) : ‖rowAct g x‖ ≤ stretch g * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (stretch_nonneg _) (norm_nonneg _))).mpr
    fun i => (norm_act_le g (x i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (stretch_nonneg _))

@[simp] lemma Pairing.area_rowAct (ω : Pairing ι) (g : G) (x : ι → ℂ) :
    ω.area (rowAct g x) = ω.area x := by
  apply Complex.ofReal_injective
  rw [ofReal_area, ofReal_area, vx_rowAct, vy_rowAct]
  have hdet := congrArg Complex.ofReal (SL2.det g)
  push_cast at hdet
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, self,
    smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [ω.comm (vy x) (vx x)]
  linear_combination (ω.bilin (vx x) (vy x)) * hdet

end OAI.NumberTheory.Transcendence.Arcs
