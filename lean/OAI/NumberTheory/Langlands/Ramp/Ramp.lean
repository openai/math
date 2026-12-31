module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.FunLike.Basic
import Mathlib.Tactic.Linarith

/-!
# Ramps

Monotone 1-Lipschitz real functions. Coordinates for two-point apartments.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

structure Ramp where
  toFun : ℝ → ℝ
  bound' : ∀ x y, toFun x - toFun y ≤ max (x - y) 0

namespace Ramp

instance : FunLike Ramp ℝ ℝ where
  coe := toFun
  coe_injective := by
    rintro ⟨f⟩ ⟨g⟩ h
    cases h
    rfl

@[ext] theorem ext {f g : Ramp} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

variable (f g : Ramp)

theorem bound (x y : ℝ) : f x - f y ≤ max (x - y) 0 :=
  f.bound' x y

theorem monotone : Monotone f := fun x y h =>
  sub_nonpos.mp ((f.bound x y).trans (max_le (sub_nonpos.mpr h) le_rfl))

theorem sub_le {x y : ℝ} (h : x ≤ y) : f y - f x ≤ y - x :=
  (f.bound ..).trans (max_le le_rfl (sub_nonneg.mpr h))

theorem abs_sub_le (x y : ℝ) : |f x - f y| ≤ |x - y| :=
  abs_sub_le_iff.mpr ⟨(f.bound ..).trans (max_le (le_abs_self _) (abs_nonneg _)),
    (f.bound ..).trans (max_le (le_trans (le_abs_self _) (abs_sub_comm y x).le)
      (abs_nonneg _))⟩

theorem abs_le (x : ℝ) : |f x| ≤ |x| + |f 0| := by
  calc
    |f x| = |(f x - f 0) + f 0| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add (by simpa using f.abs_sub_le x 0) le_rfl)

theorem lipschitz : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using f.abs_sub_le x y

theorem continuous : Continuous f := f.lipschitz.continuous

instance : LE Ramp := ⟨fun f g => ⇑f ≤ g⟩
instance : LT Ramp := ⟨fun f g => ⇑f < g⟩

instance : Max Ramp := ⟨fun f g => ⟨fun x => max (f x) (g x), fun x y => by
  rw [sub_le_iff_le_add, add_max]
  exact max_le_max (sub_le_iff_le_add.mp (f.bound x y)) (sub_le_iff_le_add.mp (g.bound x y))⟩⟩

instance : Min Ramp := ⟨fun f g => ⟨fun x => min (f x) (g x), fun x y => by
  rw [sub_le_iff_le_add, add_min]
  exact min_le_min (sub_le_iff_le_add.mp (f.bound x y)) (sub_le_iff_le_add.mp (g.bound x y))⟩⟩

instance : DistribLattice Ramp :=
  Function.Injective.distribLattice _ DFunLike.coe_injective Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

@[simp] theorem sup_apply (x : ℝ) : (f ⊔ g) x = max (f x) (g x) := rfl
@[simp] theorem inf_apply (x : ℝ) : (f ⊓ g) x = min (f x) (g x) := rfl

/-- Constant ramp. -/
def const (a : ℝ) : Ramp := ⟨fun _ => a, by simp⟩

instance : Zero Ramp := ⟨const 0⟩

/-- Identity ramp. -/
def id : Ramp := ⟨fun x => x, fun _ _ => le_max_left ..⟩

/-- Vertical translate. -/
def add (a : ℝ) : Ramp :=
  ⟨fun x => f x + a, fun x y => by rw [add_sub_add_right_eq_sub]; exact f.bound x y⟩

@[simp] theorem const_apply (a x : ℝ) : const a x = a := rfl
@[simp] theorem zero_apply (x : ℝ) : (0 : Ramp) x = 0 := rfl
@[simp] theorem id_apply (x : ℝ) : id x = x := rfl
@[simp] theorem add_apply (a x : ℝ) : f.add a x = f x + a := rfl

@[simp] theorem add_zero : f.add 0 = f := by ext; simp
@[simp] theorem add_add (s t : ℝ) : (f.add s).add t = f.add (s + t) := by ext; simp [add_assoc]

/-- Linear interpolation. Clamped outside [0,1]. -/
def mix (t : ℝ) : Ramp :=
  let u := max 0 (min t 1)
  ⟨fun x => (1 - u) * f x + u * g x, fun x y => by
    have hu : 0 ≤ u := le_max_left ..
    have hv : 0 ≤ 1 - u := sub_nonneg.mpr (max_le zero_le_one (min_le_right ..))
    linarith [mul_le_mul_of_nonneg_left (f.bound x y) hv,
      mul_le_mul_of_nonneg_left (g.bound x y) hu]⟩

theorem mix_apply {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    f.mix g t x = (1 - t) * f x + t * g x := by
  let u := max 0 (min t 1)
  change (1 - u) * f x + u * g x = _
  rw [show u = t by simp only [u, min_eq_left ht', max_eq_right ht]]

@[simp] theorem mix_zero : f.mix g 0 = f := by ext; simp [mix_apply _ _ le_rfl zero_le_one]
@[simp] theorem mix_one : f.mix g 1 = g := by ext; simp [mix_apply _ _ zero_le_one le_rfl]

end Ramp
end OAI.NumberTheory.Langlands
