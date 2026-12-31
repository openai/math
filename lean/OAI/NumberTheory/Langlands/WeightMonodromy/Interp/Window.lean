module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Active
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Postage.Postal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-! Slow clocks and stops. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands ArithmeticGeometry.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real

variable [Scope]

lemma slow_clock {a b c d : HR} (p : 0 < a) (ha : Infinitesimal a)
    (hb : Infinitesimal b) (hc : Infinitesimal c) (hd : Infinitesimal d) :
    ∃ _ : Clock, Negligible fuel a ∧ Negligible base b ∧ Negligible base c ∧
      Negligible base d := by
  let x := a + |b| + |c| + |d|
  have px : 0 < x := by unfold x; positivity
  have h := huge_inv.mpr ⟨px, ((ha.add hb.abs).add hc.abs).add hd.abs⟩
  obtain ⟨clk,_,g⟩ := start_clock (huge_log h) h (gap_log h)
  have n := (negligible_iff px.ne').mpr g.not_moderate
  have m := (between.trans credit).moderate.of_negligible n
  refine ⟨clk,n.mono (leO_of_abs_le ?_), m.mono (leO_of_abs_le ?_),
    m.mono (leO_of_abs_le ?_), m.mono (leO_of_abs_le ?_)⟩
  all_goals
    rw [abs_of_pos px]
    try rw [abs_of_pos p]
    unfold x
    linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]

def stops (T : ℝ) : Stops := ⟨exp (T/40), 1/10⟩

variable {T : ∀ [Tick], ℝ}
variable [PeriodRings] {p : ℕ} [Fact p.Prime] {X : Input p} {K : ℝ} {d : ℕ}
variable [Clock] {m : ∀ [Tick], ℕ} {c : ∀ [Tick], Cartridge X m}

lemma Rated.postage (h : Rated K d c) (ht : Huge (glim T))
    {E : ∀ [Tick], Finset Nat.Primes}
    (slow : Negligible fuel (glim T)⁻¹)
    (small : Negligible base (glim (Pack.mass E / T))) :
    Postage c.L (stops T) T E where
  large := grows ht _
  threshold := by
    pulse [h.ok,grows ht (8*K)] with hc t
    linarith only [t,hc.threshold]
  growth := by
    pulse
    simp only [stops, ← exp_nat_mul, exp_le_exp]
    exact le_of_eq (by ring)
  good := by
    pulse [h.ok,good_band X ht,grows ht 0] with hc g t
    intro k hk
    rw [hc.good]
    apply g
    have b := Pack.mem_band.mp hk
    exact Pack.mem_band.mpr ⟨b.1, le_trans b.2 (by linarith)⟩
  small := by
    unfold stops
    simp only [div_eq_mul_inv, glim_mul] at small ⊢
    exact small.mul_moderate (limited_std _).moderate
  loaded := by
    constructor
    · pulse [grows ht 0] with t
      unfold stops
      exact ⟨one_le_exp (by positivity), show 0 < (1:ℝ)/10 by norm_num, le_rfl⟩
    · apply (((limited_std 40).moderate).mul_negligible slow).mono (leO_of_abs_le ?_)
      pulse [grows ht 1] with t
      change |(exp (T/40))⁻¹| ≤ |40*T⁻¹|
      have t0 : 0 < T := lt_of_lt_of_le zero_lt_one t
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity),
        show (40:ℝ)*T⁻¹ = (T/40)⁻¹ by rw [inv_div,div_eq_mul_inv]]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (T/40)])

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
