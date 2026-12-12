module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Horizontal frames and Veronese disks

Matrices act on column vectors. For an adapted holomorphic frame g, the form g⁻¹g′ raises degree
by one. The exponential of the shift gives a Veronese disk of flags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Metric Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {ι α : Type*} [Fintype α] [DecidableEq α]

/-- Horizontal-disk condition. Invertibility will be ensured separately. -/
structure Horizontal (deg : α → ℤ) (g : ℂ → Matrix α α ℂ) : Prop where
  hol : AnalyticOnNhd ℂ g (closedBall 0 1)
  step : ∀ z ∈ closedBall (0 : ℂ) 1,
    ShiftHomog deg deg 1 ((g z)⁻¹ * deriv g z)

/-- A family of horizontal disks converging uniformly to 1.
This uses `Matrix.Norms.Operator`. -/
structure ShrinkingDisk (l : Filter ι) (deg : α → ℤ) (g : ι → ℂ → Matrix α α ℂ) : Prop where
  horiz : ∀ᶠ i in l, Horizontal deg (g i)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) 1, ‖g i z - 1‖ ≤ ε

variable {l : Filter ι} {deg : α → ℤ} {g : ι → ℂ → Matrix α α ℂ}

theorem ShrinkingDisk.uniform (h : ShrinkingDisk l deg g) {p : Matrix α α ℂ → Prop}
    (hp : ∀ᶠ x in 𝓝 1, p x) :
    ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) 1, p (g i z) := by
  obtain ⟨ε, hε, he⟩ := nhds_basis_closedBall.mem_iff.mp hp
  filter_upwards [h.small ε hε] with i hi
  intro z hz
  exact he (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hi z hz))

theorem ShrinkingDisk.tendsto (h : ShrinkingDisk l deg g) (z : ι → closedBall (0 : ℂ) 1) :
    Tendsto (fun i => g i (z i)) l (𝓝 1) :=
  tendsto_def.mpr fun _ hp => (h.uniform hp).mono fun i hi => hi _ (z i).property

theorem ShrinkingDisk.tendsto_inv (h : ShrinkingDisk l deg g) (z : ι → closedBall (0 : ℂ) 1) :
    Tendsto (fun i => (g i (z i))⁻¹) l (𝓝 1) := by
  have hc := continuousAt_matrix_inv (1 : Matrix α α ℂ) (by
    rw [Ring.inverse_eq_inv', Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero)
  simpa only [Function.comp_def, inv_one] using hc.tendsto.comp (h.tendsto z)

theorem ShrinkingDisk.isUnit (h : ShrinkingDisk l deg g) :
    ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (g i z) :=
  h.uniform (Units.isOpen.mem_nhds isUnit_one)

/-- String exponential for a single flag, one wire in each consecutive grade. -/
def vine (d : ℕ) (t : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if j ≤ i then t ^ (i.val - j.val) / (i.val - j.val).factorial else 0

variable {d : ℕ}

theorem vine_apply (t : ℂ) (i j : Fin d) : vine d t i j =
    if j ≤ i then t ^ (i.val - j.val) / (i.val - j.val).factorial else 0 :=
  rfl

def stem (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

theorem stem_apply (i j : Fin d) :
    stem d i j = if i.val = j.val + 1 then 1 else 0 := rfl

theorem stem_pow_apply (n : ℕ) (i j : Fin d) :
    (stem d ^ n) i j = if i.val = j.val + n then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [stem_apply, ih, ite_mul, one_mul, zero_mul]
    split
    · rename_i he
      let k : Fin d := ⟨j.val + n, by omega⟩
      rw [Finset.sum_eq_single k]
      · simp [he, k, Nat.add_assoc]
      · intro k' _ h
        rw [ite_eq_right (by simp [k, Fin.ext_iff] at h; omega)]
      · simp
    · exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> first | rfl | omega

theorem stem_nil (d : ℕ) : stem d ^ d = 0 := by
  ext i j
  rw [stem_pow_apply, ite_eq_right (by omega), Matrix.zero_apply]

theorem vine_exp (d : ℕ) (t : ℂ) :
    vine d t = NormedSpace.exp (t • stem d) := by
  rw [Grid.exp_of_pow_zero ℂ (d := d) (by rw [smul_pow, stem_nil, smul_zero])]
  ext i j
  rw [vine_apply, Matrix.sum_apply]
  simp only [smul_pow, Matrix.smul_apply, stem_pow_apply]
  split
  · rw [Finset.sum_eq_single (i.val - j.val)]
    · rw [ite_eq_left (by omega)]
      simp [div_eq_inv_mul]
    · intro n _ hn
      rw [ite_eq_right (by omega), smul_zero, smul_zero]
    · simp; omega
  · symm
    apply Finset.sum_eq_zero
    intro n _
    rw [ite_eq_right (by omega), smul_zero, smul_zero]

@[simp] theorem vine_zero (d : ℕ) : vine d 0 = 1 := by
  simp [vine_exp]

theorem vine_add (d : ℕ) (t u : ℂ) : vine d (t + u) = vine d t * vine d u := by
  simp only [vine_exp, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

theorem vine_neg (d : ℕ) (t : ℂ) : vine d (-t) = (vine d t)⁻¹ := by
  rw [vine_exp, vine_exp, neg_smul, Matrix.exp_neg]

theorem vine_isUnit (d : ℕ) (t : ℂ) : IsUnit (vine d t) :=
  vine_exp d t ▸ Matrix.isUnit_exp _

@[fun_prop]
theorem vine_continuous (d : ℕ) : Continuous (vine d) := by
  simp_rw [funext (vine_exp d)]
  fun_prop

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
