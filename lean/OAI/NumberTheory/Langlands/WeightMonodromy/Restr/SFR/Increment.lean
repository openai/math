module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type}

open Classical in
def dotOne (i : A) (t : ℝ) : A → ℝ := fun j => if j = i then t else 0

variable (i : A)

@[simp] theorem dot_self (t) : dotOne i t i = t := by simp [dotOne]

theorem dot_ne (t) {j} (h : j ≠ i) : dotOne i t j = 0 := by simp [dotOne, h]

theorem dot_add (t u) : dotOne i (t+u) = dotOne i t + dotOne i u := by
  ext j
  by_cases h : j = i <;> simp [dotOne, h]

@[simp] theorem dot_zero : dotOne i 0 = 0 := by ext; simp [dotOne]

theorem dot_nonneg {t} (ht : 0 ≤ t) : 0 ≤ dotOne i t :=
  fun _ => by unfold dotOne; split; exact ht; exact le_rfl

variable {H K M : ℝ} {x y : Option A → ℝ}

namespace Site

variable (s : Site A Y)

theorem here_nonneg (hx : 0 ≤ x) : 0 ≤ s.here x := by
  unfold here; cases s.addr; exact le_rfl; exact hx _

theorem here_right (hx : Right x) : s.here x = 0 := by
  unfold here; cases s.addr; rfl; exact hx _

theorem here_some {p} (hp : s.addr = some p) (x) : s.here x = x (some p) := by
  rw [here, hp]; rfl

end Site

variable [Fintype A]

theorem width_add (x y : A → ℝ) : width (x+y) = width x + width y :=
  Finset.sum_add_distrib

theorem width_sub (x y : A → ℝ) : width (x-y) = width x - width y :=
  Finset.sum_sub_distrib _ _

theorem width_zero : width (0 : A → ℝ) = 0 := by simp [width]

theorem width_nonneg {x : A → ℝ} (h : 0 ≤ x) : 0 ≤ width x :=
  Finset.sum_nonneg fun _ _ => h _

theorem width_mono : Monotone (width (A := A)) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => h _

@[simp] theorem width_dot (t) : width (dotOne i t) = t := by
  classical
  simp [width, dotOne]

namespace Increment

theorem target (hx : 0 ≤ x) (hK : 0 ≤ K) : Increment (K + width x) K x :=
  ⟨hx, hK, rfl⟩

theorem le (hx : Increment H K x) : K ≤ H :=
  hx.eq.ge.trans' (le_add_of_nonneg_right (width_nonneg hx.nonneg))

theorem big (hx : Increment H K x) : 0 ≤ H := hx.small.trans hx.le

theorem trans (hx : Increment H K x) (hy : Increment K M y) : Increment H M (x+y) :=
  ⟨add_nonneg hx.nonneg hy.nonneg, hy.small, by rw [hx.eq, hy.eq, width_add]; ring⟩

theorem dot (p : Option A) {t} (ht : 0 ≤ t) (hH : t ≤ H) :
    Increment H (H-t) (dotOne p t) :=
  ⟨dot_nonneg _ ht, sub_nonneg.mpr hH, by rw [width_dot, sub_add_cancel]⟩

theorem sub_right (hx : Increment H K x) (hy : Increment M K y)
    (h : y ≤ x) : Increment H M (x-y) :=
  ⟨sub_nonneg.mpr h, hy.big, by rw [hx.eq, hy.eq, width_sub]; ring⟩

theorem sub_left (hx : Increment H K x) (hy : Increment H M y)
    (h : y ≤ x) : Increment M K (x-y) :=
  ⟨sub_nonneg.mpr h, hx.small, by rw [width_sub]; linarith [hx.eq, hy.eq]⟩

end Increment
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
