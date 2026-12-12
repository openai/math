module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Regime
public import OAI.NumberTheory.Transcendence.VolumeComparison.TickLevel
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# Rates under budget caps

Formulas with costs separated; numeric kit especially for *Arithmetic estimates*
height/power. Charge times fixed amount small, by Tick (as also
`Closure.Claim` last limit).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open Puiseux Real Filter Topology

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
variable {S : J → ℝ} {s : GrowthBudget K e} {d : Level} {N X L A : ℝ}

theorem unit_le {k : ℝ} (hk : 0 < k) (hX : 1 ≤ X) (hl : 0 < L) (hL : L ≤ N*k) :
    1/k ≤ N*(X/L) := by
  field_simp
  calc
    _ ≤ N*k*X := hL.trans (le_mul_of_one_le_right (hl.le.trans hL) hX)
    _ = _ := by ring

variable (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : 0 < L) (hL : L ≤ N*d.k)
  (hc : (Fintype.card J : ℝ) ≤ N)
include hN hc

section
include hX hl hL

theorem total_le
    (hd : ∀ j, L ≤ S j) (hs : ∀ j, s.slope j ≤ N*X)
    (ho : d.lam * s.offset / d.R ≤ N*(X/L)) :
    1/d.k + s.delta d.lam d.R S ≤ (N + N + N*(N+1)) * (X/L) := by
  have hx : 0 < X := by positivity
  have hn : 0 < N := by positivity
  rw [s.delta_eq, add_mul, add_mul, add_assoc]
  refine add_le_add (unit_le d.k_pos hX hl hL) (add_le_add ho ?_)
  rw [mul_assoc]
  calc
    _ ≤ (Finset.univ (α := J)).card • ((N+1)*(X/L)) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
      rw [← mul_div_assoc]
      gcongr
      · linarith [hs j]
      · exact hd j
    _ ≤ _ := by
      rw [nsmul_eq_mul, Finset.card_univ]
      gcongr

theorem Cap.total_le (h : Cap d N X L A e S s) (ha : d.lam * A ≤ d.R/d.k) :
    1/d.k + s.delta d.lam d.R S ≤ (N + N + N*(N+1)) * (X/L) := by
  refine Concentration.total_le hN hX hl hL hc (fun j => (h.depths j).1) h.slope ?_
  refine le_trans ?_ (unit_le d.k_pos hX hl hL)
  rw [div_le_iff₀' d.R_pos, mul_one_div]
  exact le_trans (mul_le_mul_of_nonneg_left h.offset d.lam_pos.le) ha

def tab (N : ℝ) : ℝ := 2 * (N + N + N*(N+1))

omit hc hX hl hL in
theorem tab_pos : 0 < tab N := by unfold tab; positivity

theorem Cap.swell_le (h : Cap d N X L A e S s) (ha : d.lam * A ≤ d.R/d.k)
    (hg : d.lam * geo e 1 ≤ d.R/d.k) :
    1/d.k + s.swell.delta d.lam d.R S ≤ tab N * (X/L) := by
  have hg' : d.lam * geo e 1 / d.R ≤ 1/d.k := by
    rwa [div_le_iff₀' d.R_pos, mul_one_div]
  rw [tab, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.total_le hN hX hl hL hc ha) (by norm_num))
  have hp : 0 ≤ S := fun j => hl.le.trans (h.depths j).1
  linarith only [s.delta_swell_le d.lam_pos.le d.R_pos.le hp, hg']

end

theorem pit_le
    (hd : ∀ j, 0 ≤ S j ∧ S j ≤ N*d.k)
    (hp : ∀ j, d.lam * ((s.m j : ℝ) / (e j : ℕ)) ≤ (N+1)*(d.R/d.k)) :
    d.lam * s.pit S ≤ d.R * (N*(N*(N+1))) := by
  have hr := d.R_pos
  have hk := d.k_pos
  rw [GrowthBudget.pit, depth, Finset.mul_sum, mul_left_comm d.R]
  apply le_trans (Finset.sum_le_card_nsmul _ _ (d.R * (N * (N+1))) _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr
  · intro j _
    calc
      _ = (S j) * (d.lam * ((s.m j : ℝ) / (e j : ℕ))) := by ring
      _ ≤ (S j) * ((N+1)*(d.R/d.k)) := mul_le_mul_of_nonneg_left (hp j) (hd j).1
      _ ≤ (N*d.k) * ((N+1)*(d.R/d.k)) :=
        mul_le_mul_of_nonneg_right (hd j).2 (by positivity)
      _ = _ := by field_simp

def bar (N : ℝ) : ℝ := N*(N*(N+1))

omit hc in
theorem le_bar : N ≤ bar N :=
  le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hN (by linarith))

include hl in
theorem Cap.pit_le (h : Cap d N X L A e S s) (ha : d.lam * A ≤ d.R/d.k) :
    d.lam * s.pit S ≤ d.R * bar N := by
  refine Concentration.pit_le hN hc (fun j => ⟨hl.le.trans (h.depths j).1, (h.depths j).2⟩) ?_
  intro j
  refine le_trans (mul_le_mul_of_nonneg_left (h.pole j) d.lam_pos.le) ?_
  rw [mul_add, mul_div_cancel₀ _ d.lam_pos.ne', add_mul, one_mul]
  exact add_le_add le_rfl ha

omit hc hN

theorem eventually_tick_mul (c : ℝ) {k : ℝ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ᶠ b in atTop, tick b * c ≤ PeriodBounds.signal k n / k := by
  have hp : 0 < PeriodBounds.signal k n / k :=
    div_pos (tickLevel hk n 0).R_pos (tickLevel hk n 0).k_pos
  exact (tick_tendsto.mul_const c).eventually (ge_mem_nhds (by simpa using hp))

abbrev bearing : Bearing where
  level _ hk := tickLevel hk
  spec _ _ _ _ := ⟨rfl, by simp [tick], rfl⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration
