module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Caliper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam.Chroma
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Blade widths

For a one-ray plate test measuring at width n, we use
the pencil starting at width n/2 with slope n/2.
Its blade stops are the plate grades on this half-step pencil.
This way only positive widths are needed.

In usage, principal launch has uniform vector 1.
For measurements transported from a separate spark we also
use a beam vector, positive but not necessarily uniform.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate

open Supply Filter

variable {d : ℕ} (p : Plate d 0)

/-- Blade-stop coordinate. -/
def stopco (n : ℕ) (i : p.Point) : ℚ := n * p.notch i

def size (F : Face) (n : ℕ) (i : p.Point) : F → ℚ := fun _ => p.stopco n i

/-- Scale admissible given width cutoff. -/
def Wishes (g : ℚ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ i, g ≤ p.stopco n i

lemma stopco_min (n : ℕ) (i) : (n : ℚ)/2 ≤ p.stopco n i :=
  (by ring : (n : ℚ)/2 = n * (1/2)).trans_le
    (mul_le_mul_of_nonneg_left (p.half_le i) (by positivity))

lemma stopco_pos {n : ℕ} (h : 0 < n) (i) : 0 < p.stopco n i :=
  lt_of_lt_of_le (by positivity) (p.stopco_min n i)

lemma eventually_wishes (g) : ∀ᶠ n in atTop, p.Wishes g n := by
  obtain ⟨m,h⟩ := exists_nat_ge (2*g)
  filter_upwards [eventually_gt_atTop m] with n hn
  have : (m : ℚ) ≤ n := by exact_mod_cast hn.le
  exact ⟨by omega, fun i => le_trans (by linarith) (p.stopco_min _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam

open LatticeModifications Pair Lab Supply Filter Probe

variable {F : Type} [Field F] [NumberField F] {g : Config F} {b : Spark g}
    {x : Swatch g} (r : Beam b x) {d : ℕ} (p : Plate d 0)

def stencil (n : ℕ) : Stencil Unit x.shape :=
  ⟨r.width (n/2), fun _ => r.width (n/2)⟩

lemma label (n : ℕ) (a : ℚ) :
    (r.stencil n).label (pt a) = r.width (n * ((1 + a)/2)) := by
  rw [Stencil.label,← Euler.map_axis_expansion,Fintype.sum_unique,Stencil.mat_axis]
  change r.width _ + a • r.width _ = _
  rw [width,width,smul_smul,← add_smul]
  congr 1
  ring

lemma route (h : ℚ) (n : ℕ) :
    (r.stencil n).route (pt (Plate.z h)) = r.rate (h/2) n := by
  rw [Stencil.route_apply,← Euler.map_axis_expansion,Fintype.sum_unique,
      ← rc_axis,cx_rc,rx_axis,Stencil.mat_axis]
  funext i
  simp [pt, Plate.z, rate_apply, unitRate, stencil, width, Rat.smul_def]
  ring

lemma stop (n : ℕ) (i) :
    (r.stencil n).label (pt (p.grade i)) = r.width (p.stopco n i) :=
  r.label ..

lemma size (n : ℕ) (i) :
    (unit b).width (p.stopco n i) = p.size b.face n i := by
  funext j
  simp [unit,width,Plate.size]

/-- Every stop eventually fits a width shutter on every component. -/
lemma fits (g : ℚ) :
    ∀ᶠ n in atTop, ∀ i j, g ≤ r.width (p.stopco n i) j := by
  have h : ∀ᶠ n in atTop, ∀ j, p.Wishes (g / r.vector j) n :=
    eventually_all.mpr fun _ => p.eventually_wishes _
  exact h.mono fun _ hn i j => (div_le_iff₀ (r.pos j)).mp ((hn j).2 i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam
