module

public import OAI.NumberTheory.ShaAV.SF.Arch.Test

/-!
# Numerical parameters for the archimedean construction

Adapted from `ShaFiniteness.Arch.Params`.

Roughly `P`-scale errors are used for the ordinary formal test,
whereas `L`-scale errors are used for seed construction and the
Fekete torsion test. `fogV` bounds all final `L`-scale errors.
The color width `widthV` is split into `cellsV` equal intervals;
`rowsV` of these are allotted to margins in the tapering argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open ParamV

private lemma upDy_facts {x : ℝ} (h : 1 ≤ x) :
    x ≤ upDy x ∧ (upDy x : ℝ) ≤ 2 * x := by
  simpa [upDy, max_eq_right h] using (upDySpec x).2.2

variable (u : ParamV)

@[money_unfold] def fogV := 1 / u.L ^ (1/10 : ℝ)

@[money_unfold] def widthV (s : ℝ) := s * u.L^2000

/-- Per-step slack in formal comparator displacement. -/
@[money_unfold] def blurV := 1 / u.P ^ (44 * A)

/-- Also used as (coarse) number of probe blocks. -/
def rowsV : ℕ := upDy (u.P ^ (45 * A))

@[money_add rowsV] lemma rows_boundsV :
    u.P ^ (45 * A) ≤ rowsV u ∧ (rowsV u : ℝ) ≤ 2 * u.P ^ (45 * A) := by
  exact upDy_facts (by money)

lemma rows_dyadicV : ∃ k : ℕ, rowsV u = 2^k := (upDySpec _).2.1

instance : NeZero (rowsV u) := ⟨by money⟩

def cellsV : ℕ := upDy (rowsV u * u.L ^ 70)

@[money_add cellsV] lemma cells_boundsV :
    rowsV u * u.L ^ 70 ≤ cellsV u ∧ (cellsV u : ℝ) ≤ 2 * (rowsV u * u.L ^ 70) := by
  exact upDy_facts (by money)

lemma rows_leV : rowsV u ≤ cellsV u := by money

instance : NeZero (cellsV u) := ⟨by money⟩

/-- Grid side length for seed schedule. Also used as refinement
for absorption. -/
def seedGridV : ℕ := upDy (u.R * u.L ^ 5000)

@[money_add seedGridV] lemma seedGrid_boundsV :
    u.R * u.L ^ 5000 ≤ seedGridV u ∧ (seedGridV u : ℝ) ≤ 2 * (u.R * u.L ^ 5000) := by
  exact upDy_facts (by money)

lemma seedGrid_dyadicV : ∃ k : ℕ, seedGridV u = 2^k := (upDySpec _).2.1

instance : NeZero (seedGridV u) := ⟨by money⟩

private lemma dyadic_dvd {m n : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hn : ∃ k : ℕ, n = 2^k)
    (h : m ≤ n) : m ∣ n := by
  obtain ⟨_,rfl⟩ := hm; obtain ⟨_,rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

lemma seedGrid_dvdV : seedGridV u ∣ u.D :=
  dyadic_dvd (seedGrid_dyadicV u) ⟨_,u.D_dyadic⟩ (by money)

lemma dvd_seedGridV : u.R ∣ seedGridV u :=
  dyadic_dvd ⟨_,u.R_eq⟩ (seedGrid_dyadicV u) (by money)

lemma bins_dvdV : u.R ∣ u.D := (dvd_seedGridV u).trans (seedGrid_dvdV u)

@[money_unfold] def seedScaleV (s : ℝ) := s / u.L ^ 1003

@[money_unfold] def seedErrV := 1 / u.L ^ (1/3 : ℝ)

@[money_unfold] def seedBitsV : ℕ := u.stride * u.t

lemma seedBits_specV : u.D ≤ 2 ^ seedBitsV u := u.D_dyadic.le

lemma variance_gapV :
    2 * u.dim * (Real.log (seedGridV u) - Real.log u.R) / u.h ≤ seedErrV u ^ 2 := by
  rw [← Real.log_div (by money) (by money)]
  money

/-- Rank error for torsion tests. -/
@[money_unfold] def torFluxV := 1 / u.L ^ 30

/-- Radius for torsion test with multiplicity bound `b`. -/
@[money_unfold] def torRadiusV (b : ℝ) := 1 / ((u.R:ℝ) * b * u.L ^ 400)

/-- Rank error for ordinary formal tests. -/
@[money_unfold] def fluxV := 1 / u.P ^ (160 * A)

@[money_unfold] def radiusV := 1 / u.P ^ (2000 * A)

/-- Torsion-test localization parameters for width `w`. -/
def LocFitsV (w : ℝ) (d : ℕ) (a R : ℝ) : Prop :=
  d < u.D ∧ 0 ≤ w ∧ u.L ^ 2000 / d ≤ R ∧
    10*w ≤ a * u.L ^ 3500

variable {s : ℝ}

lemma seed_fitsV (hs : 0 < s) :
    LocFitsV u (widthV u s) (seedGridV u) (seedScaleV u s) (torRadiusV u 1) := by
  unfold LocFitsV
  money

lemma fek_fitsV (hs : 0 < s) :
    LocFitsV u (widthV u s) (u.lvl none) (s * u.L ^ 5) (torRadiusV u u.X) := by
  simp only [LocFitsV, lvl]
  money

end OAI.NumberTheory.ShaFiniteness.Arch

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth Filter

lemma Sized.dyadic_atTop {n j : ℕˢ} {a : ℝ} (hj : Sized n j a) {P : ℕ → Prop}
    (h : ∀ᶠ k in atTop, (∃ l : ℕ, k = 2^l) → P k) : ★(P j) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  have hl : (std (m : ℝ) : ℝˢ) ≤ j := by trop [hj.large]
  have hd := hj.dyadic
  standardize with hl hd
  exact hm _ (by exact_mod_cast hl) hd

end OAI.NumberTheory.ShaFiniteness
