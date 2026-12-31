module

public import OAI.NumberTheory.Langlands.Probe.Monom
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Coordinate monomials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open scoped Classical

variable {ι G : Type} [AddCommGroup G]

/-- Degree vector supported on axis `i`. -/
def axis (i : ι) : G →+ (ι → G) := AddMonoidHom.single (fun _ => G) i

@[simp] theorem axis_here (i : ι) (a : G) : axis i a i = a :=
  Pi.single_eq_same (M := fun _ => G) i a

@[simp] theorem axis_away {i j : ι} (h : j ≠ i) (a : G) : axis i a j = 0 :=
  Pi.single_eq_of_ne (M := fun _ => G) h _


theorem axis_single [DecidableEq ι] (i : ι) (a : G) :
    axis i a = Pi.single i a := by
  ext j
  obtain rfl | h := eq_or_ne j i
  · simp
  · simp [h]

variable [LinearOrder G]
namespace Monom

/-- Powers concentrated in one axis. -/
def along (d : ι → ℕ) (i : ι) (a : Fin (d i + 1) → G) (h : 0 ≤ a)
    (x y : ι → G) (deg : axis i (∑ j, a j) = y - x) : Monom d x y where
  pow := Pi.single i a
  nonneg k := by
    change 0 ≤ _
    obtain rfl | w := eq_or_ne k i
    · simpa
    · simp [w]
  degree k := by
    change _ = (y - x) k
    rw [← deg]
    obtain rfl | w := eq_or_ne k i
    · simp
    · simp [w]

/-- Single coordinate to the power `a`. -/
def coord (d : ι → ℕ) (i : ι) (j : Fin (d i + 1)) (a : G) (h : 0 ≤ a) (x : ι → G) :
    Monom d x (x + axis i a) :=
  along d i (Pi.single j a) (by
    intro k
    obtain rfl | w := eq_or_ne k j
    · simpa
    · simp [w])
    _ _ (by simp [Pi.single_apply, -map_sum])

variable (d : ι → ℕ) (i : ι)

@[simp] theorem along_pow_here (a : Fin (d i + 1) → G) (h x y deg) :
    (along d i a h x y deg).pow i = a := by simp [along]

@[simp] theorem along_pow_away (a : Fin (d i + 1) → G) (h x y deg) {k} (w : k ≠ i) :
    (along d i a h x y deg).pow k = 0 := by simp [along, w]

@[simp] theorem coord_pow_here (j) (a : G) (h x) :
    (coord d i j a h x).pow i = Pi.single j a := by simp [coord]

@[simp] theorem coord_pow_away (j) (a : G) (h x) {k} (w : k ≠ i) :
    (coord d i j a h x).pow k = 0 := by simp [coord, w]

end Monom
end OAI.NumberTheory.Langlands.Probe
