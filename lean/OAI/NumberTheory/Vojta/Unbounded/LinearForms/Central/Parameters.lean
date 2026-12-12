module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

/-!
# Parameters and rounding for central transport

Fix aperture and starting box log scale. Fix Hermite parameters to make
leakage small even for all variables. Given encoding bounds, pick a
sufficiently large log scale on the geometric grid; show that expansion
to that scale and interpolation along the wires fit in the budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open Real Filter AlgebraicTransport.Hermite

def wireCost (m ν : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (Real.log (2 + m) + H)

def wireLeak (d : ℕ) (a σ : ℝ) : ℝ :=
  10 * (d : ℝ)^3 * σ / a

def slack (d : ℕ) (L : ℝ) : ℝ :=
  exp (-L / (64 * (d : ℝ)))

theorem slack_pos (d : ℕ) (L : ℝ) : 0 < slack d L :=
  exp_pos _

/-- Grid parameters for leakage, fixed before the encoding. -/
structure Parameters (r d : ℕ) (a L : ℝ) where
  σ : ℝ
  pos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  one : σ ≤ 1
  leak : (r : ℝ) * wireLeak d a σ ≤ slack d L
  M : ℕ
  wrap : 1 ≤ slack d L * (M + 1 : ℝ)

namespace Parameters

variable {r d : ℕ} {a L : ℝ}

theorem exists_parameters (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) (L : ℝ) :
    Nonempty (Parameters r d a L) := by
  have hp := slack_pos d L
  let σ := min (slack d L * a / (r * (10 * (d : ℝ)^3))) (min (a / (2 * (d : ℝ)^3)) 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / slack d L)
  refine ⟨⟨σ, by unfold σ; positivity, min_le_of_right_le (min_le_left ..),
    min_le_of_right_le (min_le_right ..), ?_, M, ?_⟩⟩
  · rw [wireLeak, ← mul_div_assoc, div_le_iff₀ ha, ← mul_assoc,
      ← le_div_iff₀' (by positivity)]
    exact min_le_left ..
  · rw [← div_le_iff₀' hp]
    exact hM.le.trans (le_add_of_nonneg_right zero_le_one)

variable (p : Parameters r d a L)

def slope : ℝ := 2 / p.σ ^ 2 + 1

theorem slope_nonneg : 0 ≤ p.slope := by unfold slope; positivity

/-- Multiplier in the log bound for the integer masks. -/
def radius : ℝ := 1 + (r + 2) * p.slope + p.M

theorem nodes_pos {D : ℕ} (hD : 1 ≤ D) : 0 < nodes p.σ D := by
  have := p.pos
  unfold nodes
  positivity

theorem nodes_le {D : ℕ} (hD : 1 ≤ D) :
    (nodes p.σ D : ℝ) ≤ p.slope * D := by
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [mul_comm 2, mul_div_assoc, slope, add_mul, one_mul, mul_comm (D : ℝ)]
  exact add_le_add_right (by exact_mod_cast hD) _

theorem copies_pos : ∀ᶠ q : ℕ in atTop, 0 < copies p.σ q := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop p.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with q hq
  exact Nat.floor_pos.mpr hq

theorem copies_le (q : ℕ) : copies p.σ q ≤ q := by
  have := p.pos
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) p.one)

private def factor : ℝ := 10 * p.slope * (p.slope + 2)

private theorem wire_bound {D : ℕ} (hD : 1 ≤ D) {H W : ℝ} (hH : 1 + D ≤ H)
    (budget : D * H ≤ W) (q : ℕ) :
    wireCost (nodes p.σ D) (copies p.σ q) H ≤ q * p.factor * W := by
  have hB := p.slope_nonneg
  have hf : 0 ≤ p.factor := by unfold factor; positivity
  have hH0 : 0 ≤ H := (by positivity : (0 : ℝ) ≤ 1 + D).trans hH
  have hl : Real.log (2 + nodes p.σ D) + H ≤ (p.slope + 2) * H := by
    have log := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (2 : ℝ) + nodes p.σ D)
    linear_combination log + p.nodes_le hD + (p.slope + 1) * hH + hB +
      (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  unfold wireCost
  calc
    _ ≤ 10 * (p.slope * D) * q * ((p.slope + 2) * H) :=
      mul_le_mul_of_nonneg_left hl (by positivity) |>.trans (by
        gcongr
        · exact p.nodes_le hD
        · exact p.copies_le q)
    _ = q * p.factor * (D * H) := by unfold factor; ring
    _ ≤ _ := by gcongr

private theorem grid {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

/-- Uniform cost multiplier. Expansion and all coordinate shifts,
including also the return leg. -/
theorem budgets (hd : (1 : ℝ) ≤ d) (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℕ} {H W : ℝ},
      1 ≤ D → 1 + D ≤ H → D * H ≤ W → 1 ≤ W →
      ∃ T ≥ L, (∃ t : ℕ, T = (1 + 1 / (8 * (d : ℝ))) ^ t * L) ∧
        p.radius * W ≤ T / 2 ∧
        ∀ q : ℕ,
          2 * (q * T * exp L + r * wireCost (nodes p.σ D) (copies p.σ q) H) ≤
            q * C * W := by
  let b := max L (2 * p.radius)
  let c := 2 * (2 * b * exp L + r * p.factor)
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro D H W hD hH budget hW
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have lo : L ≤ b * W := (le_mul_of_one_le_right hL.le hW).trans (by gcongr; exact le_max_left ..)
  obtain ⟨T, heq, lower, upper⟩ := grid hd hL lo
  refine ⟨T, lo.trans lower, heq, ?_, fun q ↦ ?_⟩
  · rw [le_div_iff₀' (by norm_num), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) hW0).trans lower
  · calc
      _ ≤ 2 * (q * (2 * (b * W)) * exp L + r * (q * p.factor * W)) := by
        gcongr
        exact p.wire_bound hD hH budget q
      _ = q * c * W := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_right ..

end Parameters

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
