module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt

/-!
# Numerical parameters for the archimedean construction

Roughly `P`-scale errors are used for the ordinary formal test,
whereas `L`-scale errors are used for seed construction and the
Fekete torsion test. `fog` bounds all final `L`-scale errors.
The color width `width` is split into `cells` equal intervals;
`rows` of these are allotted to margins in the tapering argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open Param

private lemma upDy_facts {x : ℝ} (h : 1 ≤ x) :
    x ≤ upDy x ∧ (upDy x : ℝ) ≤ 2 * x := by
  simpa [upDy, max_eq_right h] using (upDySpec x).2.2

variable (u : Param)

@[money_unfold] def fog := 1 / u.L ^ (1/10 : ℝ)

@[money_unfold] def width (s : ℝ) := s * u.L^100

/-- Per-step slack in formal comparator displacement. -/
@[money_unfold] def blur := 1 / u.P ^ (44 * A)

/-- Also used as (coarse) number of probe blocks. -/
def rows : ℕ := upDy (u.P ^ (45 * A))

@[money_add rows] lemma rows_bounds :
    u.P ^ (45 * A) ≤ rows u ∧ (rows u : ℝ) ≤ 2 * u.P ^ (45 * A) := by
  exact upDy_facts (by money)

lemma rows_dyadic : ∃ k : ℕ, rows u = 2^k := (upDySpec _).2.1

instance : NeZero (rows u) := ⟨by money⟩

def cells : ℕ := upDy (rows u * u.L ^ 70)

@[money_add cells] lemma cells_bounds :
    rows u * u.L ^ 70 ≤ cells u ∧ (cells u : ℝ) ≤ 2 * (rows u * u.L ^ 70) := by
  exact upDy_facts (by money)

lemma rows_le : rows u ≤ cells u := by money

instance : NeZero (cells u) := ⟨by money⟩

/-- Grid side length for seed schedule. Also used as refinement
for absorption. -/
def seedGrid : ℕ := upDy (u.r * u.L ^ 1000)

@[money_add seedGrid] lemma seedGrid_bounds :
    u.r * u.L ^ 1000 ≤ seedGrid u ∧ (seedGrid u : ℝ) ≤ 2 * (u.r * u.L ^ 1000) := by
  exact upDy_facts (by money)

lemma seedGrid_dyadic : ∃ k : ℕ, seedGrid u = 2^k := (upDySpec _).2.1

instance : NeZero (seedGrid u) := ⟨by money⟩

private lemma dyadic_dvd {m n : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hn : ∃ k : ℕ, n = 2^k)
    (h : m ≤ n) : m ∣ n := by
  obtain ⟨_,rfl⟩ := hm; obtain ⟨_,rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

lemma seedGrid_dvd : seedGrid u ∣ u.D :=
  dyadic_dvd (seedGrid_dyadic u) ⟨_,u.D_dyadic⟩ (by money)

lemma dvd_seedGrid : u.r ∣ seedGrid u :=
  dyadic_dvd ⟨_,u.r_eq⟩ (seedGrid_dyadic u) (by money)

lemma bins_dvd : u.r ∣ u.D := (dvd_seedGrid u).trans (seedGrid_dvd u)

@[money_unfold] def seedScale (s : ℝ) := s / u.L ^ 5

@[money_unfold] def seedErr := 1 / u.L ^ (1/3 : ℝ)

@[money_unfold] def seedBits : ℕ := (100 * B) * u.t

lemma seedBits_spec : u.D ≤ 2 ^ seedBits u := u.D_dyadic.le

lemma variance_gap :
    2 * (Real.log (seedGrid u) - Real.log u.r) / u.h ≤ seedErr u ^ 2 := by
  rw [← Real.log_div (by money) (by money)]
  money

/-- Rank error for torsion tests. -/
@[money_unfold] def torFlux := 1 / u.L ^ 30

/-- Radius for torsion test with multiplicity bound `b`. -/
@[money_unfold] def torRadius (b : ℝ) := 1 / (u.X * b * u.L ^ 400)

/-- Rank error for ordinary formal tests. -/
@[money_unfold] def flux := 1 / u.P ^ (160 * A)

@[money_unfold] def radius := 1 / u.P ^ (2000 * A)

/-- Allowed localization parameters for width `w`. -/
def LocFits (w : ℝ) (d : ℕ) (a ε R : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ 0 < R ∧ a ≤ w ∧
    20 * u.L ^ 2 * w ≤ ε^3 * R^2 * a * d^2

variable {s : ℝ}

lemma seed_fits (hs : 0 < s) :
    LocFits u (width u s) (seedGrid u) (seedScale u s) (torFlux u) (torRadius u 1) := by
  unfold LocFits
  money

lemma fek_fits (hs : 0 < s) :
    LocFits u (width u s) (u.lvl none) (u.jScale s none) (torFlux u) (torRadius u u.X) := by
  simp only [LocFits, lvl, jScale]
  money

lemma formal_fits (hs : 0 < s) (i : Fin u.cap) :
    LocFits u (width u s) (u.lvl (some i)) (u.jScale s (some i)) (flux u) (radius u) := by
  simp only [LocFits, lvl, jScale]
  money

open OAI.NumberTheory.RankCircuits NSA

variable {u}

@[internal] def localisation (u : Param) (n : ℕˢ) (w : ℝ) (d : ℕ)
    (j k : ℕˢ) (ε R : ℝ) : Prop :=
  ★(Jets.LocParams u d j k ε (n * (10*w)) R)

lemma LocFits.loc {d : ℕ} {a w ε R : ℝ} (h : LocFits u w d a ε R)
    {n j k : ℕˢ} (hj : Sized n j a)
    (hk : (k : ℝˢ) ≤ 2 * ((n : ℝˢ) * std w)) :
    localisation u n w d j k ε R := by
  obtain ⟨hε,hε',hR,ha,hm⟩ := h
  have hw := hj.pos.trans_le ha
  have hn : 0 < (n : ℝˢ) := by trop [hj.precision, show 0 ≤ (n : ℝˢ) by standardize; positivity]
  have hlo := hj.lower
  have hhi := hj.upper
  standardize with hk hn hlo hhi
  refine ⟨hε,hε', by positivity, hR, ?_⟩
  norm_num at hk hhi
  have hj : (j : ℝ) ≤ 2 * ((n : ℝ) * w) := hhi.trans (by gcongr)
  have hL : 1 ≤ u.L := by money only
  calc
    _ ≤ u.L * (n * (10*w) * u.L + (2*(n*w) + 2*(n*w))*u.L) := by
      gcongr ?_ * (?_ + (?_ + ?_)*?_)
      exact le_mul_of_one_le_right (by positivity) hL
    _ = n * (14 * u.L^2 * w) := by ring

    _ ≤ n * (20 * u.L^2 * w) := by gcongr; norm_num
    _ ≤ n * (ε^3 * R^2 * a * d^2) := by gcongr
    _ = ε^3 * R^2 * (n*a) * d^2 := by ring
    _ ≤ _ := by gcongr

lemma LocFits.loc_one {d : ℕ} {a w ε R : ℝ} (h : LocFits u w d a ε R)
    {n j : ℕˢ} (hj : Sized n j a) :
    localisation u n w d j 1 ε R := by
  have ha := h.2.2.2.1
  apply h.loc hj
  have hw : (0 : ℝˢ) < std w := std_strictMono (hj.pos.trans_le ha)
  rw [show ((1 : ℕˢ) : ℝˢ) = 1 by standardize; simp]
  have : 0 ≤ (n : ℝˢ) := by standardize; positivity
  trop [hj.precision]

end OAI.NumberTheory.ShaFiniteness.Arch
