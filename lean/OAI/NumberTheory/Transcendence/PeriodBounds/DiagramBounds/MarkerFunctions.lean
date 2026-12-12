module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectorCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiagramProducts

/-!
# BlockStates from grips and a bank of mark-state functions

Used for *Arithmetic estimates* §10.1. Sector at cost `c` in w, on the universal
cover; mark over the arc; contragredient relabeling; and translation of
the common caps.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems Puiseux Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- Sector at radius exp(-c) with radian angle θ, for the covering map q. -/
def sectorW (c θ : ℝ) : ℂ :=
  ⟨θ / (2 * Real.pi), c / (2 * Real.pi)⟩

lemma norm_sectorW (c θ : ℝ) : ‖q (sectorW c θ)‖ = Real.exp (-c) := by
  rw [norm_q]
  unfold sectorW
  simp only
  congr 1
  field_simp

lemma sectorW_eq {c : ℝ} {z : ℂ} (h : ‖q z‖ = Real.exp (-c)) :
    sectorW c (2 * Real.pi * z.re) = z := by
  rw [norm_q, Real.exp_eq_exp] at h
  apply Complex.ext <;> simp only [sectorW, div_eq_iff (show 2 * Real.pi ≠ 0 by positivity)]
  · exact mul_comm ..
  · linarith

lemma sectorW_turn (c θ : ℝ) (n : ℤ) :
    sectorW c (θ + n • (2 * Real.pi)) = sectorW c θ + n := by
  apply Complex.ext <;> simp [sectorW, add_div, show 2 * Real.pi ≠ 0 by positivity]

variable [Digit]

abbrev Chapel.RankI (V : Chapel) (j : V.J) := (V.f j).I

/-- Mark-state functions on bands: **before** translation to [0,T]. -/
abbrev Motifs (V : Chapel) (A : Arena) :=
  ∀ (j : V.J) (r : Region), (V.f j).P.Y → A (V.RankI j × Bool → Word r)

namespace Hour

variable {V : Chapel} {I : Type} (a : Hour V I)
  {A : Arena} (t : Therm) (m : Motifs V A) {i : I}
  (p : a.Choice i) (s z : ℂ)

/-- Sample a seed in the sector, meeting the Puiseux marking by grip code. -/
def noteAt (j : V.J) (r : Region) (g : a.SectorChart j r.len) (y : (V.f j).P.Y) :
    A (V.RankI j × Bool → Word r) :=
  A.shift (run (DigitWindows.ccontra (Word r) (g.code p s z y))⁻¹ (m j r y)) (-t.l)

/-- Using the default mark. -/
def notesAt : BlockStates V.RankI a.SectorChart A :=
  fun j r g => a.noteAt t m p s z j r g (a.perch p j s (q z))

/-- Parameterized by angle. -/
def notesOn (p : a.Choice i) (c : ℝ) (s : ℂ) (θ : ℝ) : BlockStates V.RankI a.SectorChart A :=
  a.notesAt t m p s (sectorW c θ)

lemma noteAt_caps [ControlLaw]
    (j : V.J) (r : Region) (g : a.SectorChart j r.len) (y : (V.f j).P.Y)
    (h : Caps t.l t.u (m j r y)) :
    Caps 0 t.width (a.noteAt t m p s z j r g y) := by
  rw [Therm.width, sub_eq_add_neg, ← add_neg_cancel t.l]
  exact (h.run (DigitWindows.ccontraAdd (Word r) (g.code p s z y)).symm).shift _

lemma noteAt_change (j : V.J) (r : Region) (g : a.SectorChart j r.len)
    (y y' : (V.f j).P.Y) (U : (V.f j).group r.len)
    (hcode : g.code p s z y' = U * g.code p s z y)
    (hm : m j r y' = run (DigitWindows.ccontra (Word r) U) (m j r y)) :
    a.noteAt t m p s z j r g y' = a.noteAt t m p s z j r g y := by
  unfold noteAt
  rw [hm, hcode, map_mul, ← run_seq]
  congr 2
  let u := DigitWindows.ccontra (Word r) U
  let v := DigitWindows.ccontra (Word r) (g.code p s z y)
  change (u * v)⁻¹ * u = v⁻¹
  rw [mul_inv_rev, inv_mul_cancel_right]

end Hour

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
