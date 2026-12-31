module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Cap
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Congruence

/-!
# Reducing normalized representatives mod N
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) (N : ℕ) [NeZero N]

def comp (x : cap) (w : FinPlace ℚ) : w.Comp := x.val w.toPlace

theorem norm_comp (x : cap) : ‖comp x v‖ = 1 :=
  ((mem_cap _).mp x.prop).1 v

def Fits (x : cap) (a : ℤ) : Prop :=
  ∀ w : FinPlace ℚ, ‖(a : w.Comp) - comp x w‖ ≤ ‖(N : w.Comp)‖

variable {N} {x y : cap} {a b : ℤ}

theorem Fits.mod_eq (ha : Fits N x a) (hb : Fits N x b) :
    (a : ZMod N) = b := by
  rw [← sub_eq_zero, ← Int.cast_sub, detect]
  intro w
  simpa using sub_bound (ha w) (hb w)

omit [NeZero N] in
theorem Fits.mul (ha : Fits N x a) (hb : Fits N y b) :
    Fits N (x*y) (a*b) := by
  intro w
  have e : comp (x*y) w = comp x w * comp y w := rfl
  rw [Int.cast_mul,e]
  have t : (a : w.Comp) * b - comp x w * comp y w =
      (a-comp x w) * b + comp x w * (b-comp y w) := by ring
  rw [t]
  apply add_bound
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one _ _)).trans (ha w)
  · rw [norm_mul, norm_comp, one_mul]; exact hb w

variable (N)

theorem fits_exists (x : cap) : ∃ a, Fits N x a :=
  approx N (comp x) (fun _ => (norm_comp _ x).le)

def res : cap →* ZMod N where
  toFun x := (fits_exists N x).choose
  map_one' := by
    rw [← Int.cast_one]
    refine (fits_exists N 1).choose_spec.mod_eq ?_
    intro w
    simp [show comp 1 w = 1 from rfl]
  map_mul' x y := by
    rw [← Int.cast_mul]
    exact (fits_exists N _).choose_spec.mod_eq
      ((fits_exists N x).choose_spec.mul (fits_exists N y).choose_spec)

theorem res_eq (ha : Fits N x a) : res N x = (a : ZMod N) :=
  (fits_exists N x).choose_spec.mod_eq ha

omit [NeZero N] in
theorem fits_of_bad (ha : ∀ w : FinPlace ℚ, w.p.val ∣ N →
    ‖(a : w.Comp) - comp x w‖ ≤ ‖(N : w.Comp)‖) : Fits N x a := by
  intro w
  by_cases h : w.p.val ∣ N
  · exact ha w h
  rw [norm_one w h]
  exact sub_bound (IsUltrametricDist.norm_intCast_le_one _ _) (norm_comp w x).le

open Filter Topology

theorem res_locallyConstant : IsLocallyConstant (res N) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨a,ha⟩ := fits_exists N x
  have h (w : FinPlace ℚ) : ∀ᶠ y in 𝓝 x,
      ‖(a : w.Comp) - comp y w‖ ≤ ‖(N : w.Comp)‖ := by
    have hc : Continuous fun y => (a : w.Comp) - comp y w :=
      continuous_const.sub (Units.continuous_val.comp
        ((Idele.eval w.toPlace).continuous.comp continuous_subtype_val))
    have ho := IsUltrametricDist.isOpen_closedBall (0 : w.Comp)
      (show ‖(N : w.Comp)‖ ≠ 0 by simp [NeZero.ne N])
    simp only [Metric.closedBall, dist_zero_right] at ho
    exact hc.continuousAt (ho.mem_nhds (ha w))
  filter_upwards [(eventually_all_finite (bad_finite N)).mpr fun w _ => h w] with y hy
  exact (res_eq N (fits_of_bad N hy)).trans (res_eq N ha).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
