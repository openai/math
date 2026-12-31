module

public import OAI.NumberTheory.Langlands.LatticeModifications.Style
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.Tactic.Langlands.PositivityBy

/-!
# Microscopes and chips

Basic numerical data for the microscopic speed regime in Manuscript 4, Construction
`rates:design`, also §`force:units`.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Microscopic parameter M. -/
@[ext]
structure Micro where
  M : ℝ
  gt : exp 1 < M

namespace Micro

instance : Inhabited Micro :=
  ⟨⟨exp 1 + 1, lt_add_one _⟩⟩

variable (m : Micro)

/-- ℒ. -/
def lg : ℝ := log m.M

lemma M_pos : 0 < m.M := (exp_pos _).trans m.gt
lemma lg_gt : 1 < m.lg := (lt_log_iff_exp_lt m.M_pos).2 m.gt
lemma lg_pos : 0 < m.lg := zero_lt_one.trans m.lg_gt

positivity_by Micro.M _ using M_pos
positivity_by Micro.lg _ using lg_pos

@[simp] lemma exp_lg : exp m.lg = m.M := exp_log m.M_pos

/-- Worker amplitude c = ℒ⁻⁴. -/
def workerAmp : ℝ := (m.lg ^ 4)⁻¹

lemma workerAmp_pos : 0 < m.workerAmp := by unfold workerAmp; positivity

positivity_by Micro.workerAmp _ using workerAmp_pos

/-- One truncation parameter for all our lists (worker packets, recuts, spares). -/
def trunc : ℕ := ⌊log (log m.lg)⌋₊ + 1

lemma trunc_pos : 0 < m.trunc := Nat.zero_lt_succ _

positivity_by Micro.trunc _ using trunc_pos

instance : NeZero m.trunc := ⟨m.trunc_pos.ne'⟩

/-- Worker leaves indexed by `(k,b)`: width proportional to 2⁻ᵏ;
false = fine, true = finer. -/
abbrev Worker := Fin m.trunc × Bool

/-- Leaves. Scanner is `none`. -/
abbrev Leaf := Option m.Worker

lemma card_worker : Fintype.card m.Worker = m.trunc * 2 := by simp [Worker]

lemma card_leaf : Fintype.card m.Leaf = m.trunc * 2 + 1 := by simp [Leaf, Worker]

/-- Fraction of width in one worker leaf (there are two per k),
renormalized for the finite truncation. -/
def frac (w : m.Worker) : ℝ :=
  (2 ^ (w.1.val + 2))⁻¹ / (1 - (2 ^ m.trunc)⁻¹)

lemma frac_pos (w : m.Worker) : 0 < m.frac w := by
  exact div_pos (by positivity) <| sub_pos.mpr <|
    inv_lt_one_of_one_lt₀ <| one_lt_pow₀ (by norm_num) m.trunc_pos.ne'

positivity_by Micro.frac _ _ using frac_pos

/-- Target calibrated speed ν in displayed units.
We tune the free anchor bit amplitude to achieve this **total** calibration
eventually — a minor choice adjustment vs the end of §`shell:active`, which
tunes the anchor's contribution to this and thus has total calibration
asymptotically equivalent to this. -/
def nu : ℝ := m.lg ^ 30

lemma nu_pos : 0 < m.nu := by unfold nu; positivity

positivity_by Micro.nu _ using nu_pos

/-- Peak Mν, Gaussian threshold at zero score in standard deviations. -/
def peak : ℝ := m.M * m.nu

lemma peak_pos : 0 < m.peak := by unfold peak; positivity

positivity_by Micro.peak _ using peak_pos

/-- Single leaf mass p₀ of Manuscript 4 (`rates:tail`), using the Mills asymptotic
instead of the exact Gaussian integral as unit. The number of leaves is small
enough that this changes even the mass product by a factor tending to 1. -/
def tail : ℝ := exp (-(m.peak ^ 2) / 2) / (√(2 * π) * m.peak)

lemma tail_pos : 0 < m.tail := by unfold tail; positivity

positivity_by Micro.tail _ using tail_pos

/-- The chip mass p_i (`force:units`), product of leaf masses.
With our choice it happens to depend only on M. -/
def mass : ℝ := m.tail ^ Fintype.card m.Leaf

lemma mass_pos : 0 < m.mass := by unfold mass; positivity

positivity_by Micro.mass _ using mass_pos

end Micro

open Filter Topology

/-- Optional displacement cube specifications. The geometric data are side and style.
Eta controls negligible border losses in packing arguments; freely choose it
slowly enough for the specified cubes (for a fixed word). -/
structure RadiusSchedule where
  side : Micro → ℝ
  style : CubeStyle
  eta : Micro → ℝ
  lower : ∀ m, exp (-(m.lg ^ (7.51 : ℝ))) ≤ side m
  upper : ∀ m, side m ≤ 1
  eta_lower : ∀ m, m.lg⁻¹ ≤ eta m
  eta_upper : ∀ m, eta m ≤ 1
  small : Tendsto eta (comap Micro.M atTop) (𝓝 0)
  thin : Tendsto (fun m => side m / eta m) (comap Micro.M atTop) (𝓝 0)

/-- A chip, without its geometry or clocks. -/
@[ext]
structure Chip where
  width : ℝ
  expo : ℝ
  width_pos : 0 < width
  expo_min : 1/100 ≤ expo
  expo_max : expo ≤ 1
  radius : Option RadiusSchedule := none

namespace Chip

instance : Inhabited Chip := ⟨⟨1, 1, one_pos, by norm_num, le_rfl, none⟩⟩

variable (x : Chip) (m : Micro)

lemma expo_pos : 0 < x.expo := lt_of_lt_of_le (by norm_num) x.expo_min

positivity_by Chip.expo _ using expo_pos
positivity_by Chip.width _ using width_pos

/-- Scanner amplitude l_i. -/
def amp : ℝ := m.lg ^ (-x.expo)

lemma amp_pos : 0 < x.amp m := by unfold amp; positivity

positivity_by Chip.amp _ _ using amp_pos

/-- Speed L_i. -/
def speed : ℝ := m.M ^ 2 * x.amp m

lemma speed_pos : 0 < x.speed m := by unfold speed; positivity

positivity_by Chip.speed _ _ using speed_pos

/-- Side exponent for our canonical cubes, small enough to freeze workers. -/
def bronzeExponent : ℝ := 7.54 - x.expo / 50

lemma bronzeExponent_lower : 7.52 ≤ x.bronzeExponent := by
  unfold bronzeExponent; linarith [x.expo_max]

lemma bronzeExponent_upper : x.bronzeExponent ≤ 7.54 := by
  unfold bronzeExponent; linarith [x.expo_pos]

/-- Displacement cube specifications. -/
def side : ℝ := x.radius.elim (exp (-(m.lg ^ x.bronzeExponent))) (·.side m)
def style : CubeStyle := x.radius.elim none RadiusSchedule.style
def eta : ℝ := x.radius.elim m.lg⁻¹ (·.eta m)

lemma side_canonical (h : x.radius = none) : x.side m = exp (-(m.lg ^ (7.54 - x.expo / 50))) := by
  unfold side; rw [h]; rfl

lemma side_lower : exp (-(m.lg ^ (7.54 : ℝ))) ≤ x.side m := by
  unfold side
  cases x.radius with
  | none => exact exp_le_exp.mpr <| neg_le_neg <|
      rpow_le_rpow_of_exponent_le m.lg_gt.le x.bronzeExponent_upper
  | some r =>
    refine le_trans ?_ (r.lower m)
    exact exp_le_exp.mpr <| neg_le_neg <|
      rpow_le_rpow_of_exponent_le m.lg_gt.le (by norm_num)

lemma side_pos : 0 < x.side m := (exp_pos _).trans_le (x.side_lower m)

lemma side_le_one : x.side m ≤ 1 := by
  unfold side
  cases x.radius with
  | none =>
    change exp (-(m.lg ^ x.bronzeExponent)) ≤ 1
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  | some r => exact r.upper m

lemma eta_lower : m.lg⁻¹ ≤ x.eta m := by
  unfold eta
  cases x.radius with
  | none => exact le_rfl
  | some r => exact r.eta_lower m

lemma eta_le_one : x.eta m ≤ 1 := by
  unfold eta
  cases x.radius with
  | none => exact inv_le_one_of_one_le₀ m.lg_gt.le
  | some r => exact r.eta_upper m

lemma eta_pos : 0 < x.eta m := (inv_pos.mpr m.lg_pos).trans_le (x.eta_lower m)

positivity_by Chip.eta _ _ using eta_pos

positivity_by Chip.side _ _ using side_pos

end Chip

end OAI.NumberTheory.Langlands.LatticeModifications
