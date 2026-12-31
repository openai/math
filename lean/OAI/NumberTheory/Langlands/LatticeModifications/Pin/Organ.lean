module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedFocus
public import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant

/-!
# Oscillator tuning

Use the actual row weight, and literal floor, to make counting
inequalities exact (the switches have a little slack in their
required secants). Also prepaid is an inter-packet margin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Real

def reed (m : Micro) := m.lg ^ (-4000 : ℝ)
lemma reed_pos (m) : 0 < reed m := by unfold reed; positivity

/-- Grid margin. -/
def notch (m : Micro) := m.lg⁻¹
lemma notch_pos (m) : 0 < notch m := by unfold notch; positivity

/-- Oscillator tuning. Mesh yield at `μ`, switch secant requirement
at `a`, `0 < a < μ`. -/
structure Organ (x : Chip) (m : Micro) where
  μ : ℝ
  a : ℝ
  hm : m.Giant
  hμ : m.Wrap μ
  ha : m.Wrap a
  margin : m.Wrap (μ-a)

namespace Organ

variable {x : Chip} {m : Micro} (o : Organ x m)

def wt (_o : Organ x m) := m.wt (x.oscW m)

def vote := o.wt * x.amp m

/-- Slope per unit onset length. -/
def scale := o.vote * reed m

/-- Total count budget. -/
def mass := x.speed m * ((1+notch m)*o.scale)

def n : ℕ := ⌊o.mass / (2 * o.μ^2)⌋₊

def amp := x.amp m * m.M * √(o.wt / o.n)

lemma wt_pos : 0 < o.wt := m.wt_pos _

lemma vote_pos : 0 < o.vote := mul_pos o.wt_pos (x.amp_pos m)

lemma scale_pos : 0 < o.scale := mul_pos o.vote_pos (reed_pos m)

lemma mass_pos : 0 < o.mass :=
  mul_pos (x.speed_pos m) (mul_pos (add_pos one_pos (notch_pos _)) o.scale_pos)

lemma chip (_o : Organ x m) : m.lg⁻¹ ≤ x.amp m ∧ x.amp m ≤ 1 := by
  unfold Chip.amp
  exact ⟨rpow_neg_one _ ▸ rpow_le_rpow_of_exponent_le m.lg_gt.le
    (neg_le_neg x.expo_max),rpow_le_one_of_one_le_of_nonpos m.lg_gt.le
      (neg_nonpos.mpr x.expo_pos.le)⟩

lemma wt_bounds : m.lg ^ (-3001 : ℝ) ≤ o.wt ∧ o.wt ≤ m.lg ^ (-2998 : ℝ) := by
  constructor <;> growth unfold [wt,Chip.oscW] [o.hm,o.chip,
    m.le_wt (x.oscW_pos m),m.wt_le (x.oscW_pos m)]

lemma vote_bounds : m.lg ^ (-3002 : ℝ) ≤ o.vote ∧ o.vote ≤ m.lg ^ (-2998 : ℝ) := by
  constructor <;> growth unfold [vote] [o.hm,o.chip,o.wt_bounds]

lemma scale_bounds : m.lg ^ (-7002 : ℝ) ≤ o.scale ∧ o.scale ≤ m.lg ^ (-6998 : ℝ) := by
  constructor <;> growth unfold [scale,reed] [o.hm,o.vote_bounds]

lemma counts : 2 * o.μ^2 * o.n ≤ o.mass ∧ o.mass < 2 * o.μ^2 * ((o.n:ℝ)+1) := by
  have hp : 0 < 2 * o.μ^2 := by have := o.hμ.pos; positivity

  exact ⟨(le_div_iff₀' hp).mp (Nat.floor_le (div_nonneg o.mass_pos.le hp.le)),
    (div_lt_iff₀' hp).mp (Nat.lt_floor_add_one _)⟩

lemma n_bounds : m.M ≤ (o.n:ℝ) ∧ (o.n:ℝ) ≤ m.M^2 := by
  constructor <;> growth unfold [mass,notch,Chip.speed] [o.hm,o.chip,o.scale_bounds,o.hμ,o.counts]

lemma pos : 0 < (o.n:ℝ) := lt_of_lt_of_le m.M_pos o.n_bounds.1

lemma n_pos : 0 < o.n := by exact_mod_cast o.pos

lemma amp_pos : 0 < o.amp := by
  have := o.pos
  have := o.wt_pos
  unfold amp
  positivity

lemma amp_le : o.amp ≤ m.M := by
  growth unfold [amp] [o.hm,o.chip,o.wt_bounds,o.n_bounds]

private lemma safe :
    (o.a+notch m)^2 * ((1+notch m)*(1+reed m/2)) ≤ o.μ^2 := by
  have h : reed m / 2 ≤ notch m := by growth unfold [reed,notch] [o.hm]
  have n := notch_pos m
  have a := o.ha.pos
  grw [h]
  rw [← sq,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have : notch m * (1 + o.a + notch m) ≤ o.μ-o.a := by
    growth unfold [notch] [o.hm,o.margin,o.ha]
  linarith

lemma secant :
    (o.a+notch m)^2 * 2 * (1+reed m/2) ≤ o.amp^2 * reed m := by
  have hn := mul_pos (add_pos one_pos (notch_pos m)) o.pos
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = 2 * ((o.a+notch m)^2 * ((1+notch m)*(1+reed m/2))) * o.n := by ring
    _ ≤ 2 * o.μ^2 * o.n := by grw [o.safe]
    _ ≤ o.mass := o.counts.1
    _ = _ := by
      rw [amp,mul_pow,sq_sqrt (div_nonneg o.wt_pos.le o.pos.le)]
      rw [mass,Chip.speed,scale,vote]
      have := o.pos
      field_simp

end Organ
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
