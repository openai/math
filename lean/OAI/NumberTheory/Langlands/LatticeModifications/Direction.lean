module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Costed scripts

Core API at the interface of geometric and analytic charge.
See papers 4 (charging) and 5 (caps).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab

/-- Cost tag on a measurement. `j` is differentiation order, `c` the
symbol-cost bound, and `dep` budgets threshold payments. -/
structure RateTag where
  j : ℕ
  c : ℝ
  dep : ℕ

/-- Upper estimate per mass, with units restored. -/
structure Tariff where
  rate : RateTag → ℝ
  nonneg : ∀ t, 0 ≤ rate t

namespace Tariff

variable (T : Tariff) (t : RateTag)

/-- The bound if budget allows radius `r` of payment. -/
def bill (r : ℝ) := T.rate t / r ^ t.j

theorem bill_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ T.bill t r :=
  div_nonneg (T.nonneg t) (pow_nonneg hr _)

/-- Charging mass in units scaled by `a` incurs a ratio `a^(-j)`. -/
theorem bill_mul (a r : ℝ) :
    T.bill t (a * r) = T.bill t r / a ^ t.j := by
  simp only [bill, div_eq_mul_inv, mul_pow, mul_inv_rev, mul_assoc]

end Tariff

/-- A payment stage: symbolic desk with a label cone (`cone`) and a route into it
from a given width cone (`base`, typically sends labels into a face). -/
structure Direction {σ : Type} (base : Lab σ) where
  desk : Desk
  cone : Lab desk.ι
  old : Route σ desk.ι

namespace Direction

variable {σ : Type} {L : Lab σ} (d : Direction L)

/-- The route sends the origin to the origin, widths to closed-tube labels. -/
structure Valid : Prop where
  zero : d.old 0 = 0
  safe : d.old.Safe L d.cone

/-- Budget with aperture at imaginary label `y` (in possibly the closed cone).
At pure imaginary price `i y`, this will justify a charge estimate through
any platform stamping the script.

`free` directions need room both ways. In contrast for `pay` directions
we need only one way: from `y` to `y - r • v` (`v` expresses *relaxation*).
-/
structure Cheap (s : d.desk.Script) (t : RateTag) (r : ℝ) (y : d.desk.ι → ℝ) : Prop where
  sound : d.desk.Sound s
  pos : 0 < r
  nn : d.cone.NN y
  budget : ∃ pay free,
    d.desk.Budget s t.j t.c pay [d.desk.top] free t.dep ∧
    (∀ x ∈ free, d.cone.Fits (r • x) y) ∧
    (∀ e ∈ pay, d.cone.Le (r • d.desk.v e) y)

/-- Claim with some aperture through an old (width) payment. -/
def Eligible (s : d.desk.Script) :=
  ∃ t r y, L.NN y ∧ d.Cheap s t r (d.old.vec y)

variable {d} {s : d.desk.Script} {t : RateTag} {r : ℝ}

theorem Cheap.eligible {y} (h : d.Cheap s t r (d.old.vec y)) (hy : L.NN y) :
    d.Eligible s :=
  ⟨t, r, y, hy, h⟩

theorem Eligible.sound (h : d.Eligible s) : d.desk.Sound s := by
  obtain ⟨_, _, _, _, p⟩ := h
  exact p.sound

variable {y z : d.desk.ι → ℝ} {a : ℝ}

theorem Cheap.mono (h : d.Cheap s t r y) (g : d.cone.Le y z) : d.Cheap s t r z := by
  obtain ⟨p, f, c, i, j⟩ := h.budget
  exact ⟨h.sound, h.pos, h.nn.mono g, p, f, c,
    fun x hx => (i x hx).mono g, fun e he => (j e he).trans g⟩

theorem Cheap.smul (h : d.Cheap s t r y) (ha : 0 < a) :
    d.Cheap s t (a * r) (a • y) := by
  obtain ⟨p, f, c, i, j⟩ := h.budget
  refine ⟨h.sound, mul_pos ha h.pos, h.nn.smul ha.le, p, f, c, ?_, ?_⟩
  · exact fun x hx => by rw [mul_smul]; exact (i x hx).smul ha.le
  · exact fun e he => by rw [mul_smul]; exact (j e he).smul ha.le

theorem Cheap.shrink (h : d.Cheap s t r y) (ha : 0 < a)
    (g : d.cone.Le y (a • z)) : d.Cheap s t (a⁻¹ * r) z := by
  simpa only [inv_smul_smul₀ ha.ne'] using (h.mono g).smul (inv_pos.mpr ha)

theorem Cheap.reach (h : d.Cheap s t r y) (hz : d.cone.Pos z) :
    ∃ r', d.Cheap s t r' z :=
  let ⟨_, ha, g⟩ := hz.exists_fits y
  ⟨_, h.shrink ha g.le⟩

/-- Eligible scripts have aperture at any open payment in the width cone. -/
theorem Eligible.reach (h : d.Eligible s) (hd : d.Valid) {w} (hw : L.Pos w) :
    ∃ t r, d.Cheap s t r (d.old.vec w) := by
  obtain ⟨_, _, z', _, c⟩ := h
  obtain ⟨_, ha, hle⟩ := hw.exists_fits z'
  exact ⟨_, _, c.shrink ha (by rw [← map_smul]; exact hd.safe.le hle.le)⟩

end Direction
end OAI.NumberTheory.Langlands.LatticeModifications
