module

public import OAI.NumberTheory.Langlands.Separation.TwoCodes
public import OAI.NumberTheory.Langlands.ArrayWidth
public import OAI.NumberTheory.Langlands.GaussianWidth
import OAI.NumberTheory.Langlands.Score.NormalizedD1

/-!
# Gaussian test on a sum of slots

Key inequality bounding the L¹ switch by expected width,
up to motion errors under two specified matrices. Combines
Walsh, two codes and Gaussian comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open GaussianRows Score

variable {X Y R : Type} [Fintype R] [Fintype Y]

open scoped Classical in
def fresh (Y : Type) [Fintype Y] : GaussianRows Y where
  Col := Y
  row y z := if z = y then 1 else 0

@[simp] theorem var_fresh (y : Y) : (fresh Y).var y = 1 := by
  classical
  change (∑ z : Y, (if z = y then (1:ℝ) else 0)^2) = 1
  simp

theorem inc_fresh [DecidableEq Y] (y z : Y) :
    (fresh Y).inc y z = if y = z then 0 else 2 := by
  by_cases h : y = z
  · subst y; simp
  rw [ite_eq_right h]
  have e (a : Y) : ((fresh Y).row y a - (fresh Y).row z a)^2 =
      (if a = y then (1:ℝ) else 0) + (if a = z then 1 else 0) := by
    by_cases hay : a = y
    · simp [fresh, hay, h]
    by_cases haz : a = z <;> simp [fresh, hay, haz, Ne.symm h]
  change (∑ a : Y, ((fresh Y).row y a - (fresh Y).row z a)^2) = _
  simp [e, Finset.sum_add_distrib]; norm_num

/-- Independent standard Gaussian per value, summed across slots. -/
def wind (f : X → R → Y) : GaussianRows X where
  Col := R × Y
  row x p := (fresh Y).row (f x p.1) p.2

theorem var_wind (f : X → R → Y) (x : X) :
    (wind f).var x = Fintype.card R := calc
  _ = ∑ i, (fresh Y).var (f x i) := Fintype.sum_prod_type _
  _ = _ := by simp

theorem inc_wind (f : X → R → Y) (x z : X) :
    (wind f).inc x z = ∑ i, (fresh Y).inc (f x i) (f z i) :=
  Fintype.sum_prod_type _

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  [Fintype X] {F : Score (Sb (copies X E))}

theorem wind_le_sum (hf : F.L2) (f : X → R → Y) :
    F.gwidth (wind f) ≤ ∑ i, F.gwidth ((fresh Y).pull (f · i)) :=
  gwidth_le_sum hf _ _ fun x z => (inc_wind f x z).le

variable {L : ℕ} (f : X ≃ (R → Bits L))

omit [Fintype X] in
private theorem inc_misses (x z) : (wind f).inc x z = misses f x z * 2 := by
  rw [inc_wind, misses, ← Finset.sum_boole, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [inc_fresh]
  split <;> simp [*]

open ArrayLens MeasureTheory

theorem gwidth_focus (F : Score (Sb (copies X E))) (p : ArrayLens Y X)
    (Z : GaussianRows Y) : (p.focus F).gwidth Z = F.gwidth (Z.pull p.get) := by
  simp only [gwidth, width_focus]
  rfl

theorem gwidth_flag [Nonempty Y] (F : Score (Sb (copies X E))) (p : ArrayLens X Y)
    (Z : GaussianRows X) : (p.flag F).gwidth (Z.pull p.get) = F.gwidth Z :=
  integral_congr_ae (.of_forall fun g => width_flag p F (Z.draw g))

theorem gwidth_apart [Nonempty X] [Nonempty R] (hf : F.L2)
    {p : ArrayLens Y R} {q : ArrayLens X R} (h : p.Apart q)
    (Z : GaussianRows Y) : (q.flag F).gwidth (Z.pull p.get) = 0 := by
  unfold gwidth
  exact (integral_congr_ae (.of_forall fun g => h.width_eq_zero hf (Z.draw g))).trans
    (integral_zero _ _)

variable [QLinear C]

theorem gwidth_pull_perm [Nonempty X] (F : Score (Sb (copies X E))) (p : Equiv.Perm X)
    (Z : GaussianRows X) :
    F.gwidth (Z.pull p) = ((MatIso.ofEquiv p).act F).gwidth Z := by
  have i := gwidth_flag ((MatIso.ofEquiv p).act F) (ofEquiv p.symm) Z
  rw [flag_ofEquiv, ← MatIso.ofEquiv_act, MatIso.ofEquiv_symm,
    MatIso.symm_act_act] at i
  exact i

def windK := absMean / 24

theorem windK_pos : 0 < windK := div_pos absMean_pos (by norm_num)

variable [Nonempty R] (hL : 8 ≤ L)

omit [Nonempty R] in
include f in
theorem card_code : Nat.card X = 2^(L * Fintype.card R) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr f, Fintype.card_fun, card_bits, pow_mul]

open scoped Classical in
def windTests (hL : 8 ≤ L) : Finset (MatIso X X) :=
  {Walsh.wave (card_code f), MatIso.ofEquiv (two_codes f hL).choose}

theorem card_windTests : (windTests f hL).card ≤ 2 := by
  classical
  unfold windTests
  exact Finset.card_le_two ..

private theorem algebra {r a b : ℕ} {x : ℝ} (hx : x ≤ 2^2) (h : r ≤ 4*(a+b)) :
    (r:ℝ) / 4^2 * x ≤ a * (2:ℝ) + b * (2:ℝ) := by
  have hr : (0:ℝ) ≤ r := by positivity
  have : (r:ℝ) ≤ 4*((a:ℝ)+b) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hx hr]

private theorem inc_comparison (x : X → ℝ) (hx : ∀ i, |x i| ≤ 1) (i j : X) :
    ((oneCol x).scale (Real.sqrt (Fintype.card R) / 4)).inc i j ≤
      ((wind f).cat ((wind f).pull (two_codes f hL).choose)).inc i j := by
  by_cases hij : i = j
  · subst j; simp
  rw [inc_scale, inc_oneCol, inc_cat, inc_pull _ (two_codes f hL).choose, inc_misses, inc_misses, div_pow,
    Real.sq_sqrt (by positivity)]
  have h : (x i - x j)^2 ≤ 2^2 := sq_le_sq' (by linarith [abs_le.mp (hx i), abs_le.mp (hx j)])
    (by linarith [abs_le.mp (hx i), abs_le.mp (hx j)])
  have a := (two_codes f hL).choose_spec i j hij
  exact algebra h a

theorem wind_switch {ε : ℝ} (hf : F.L2)
    (hm : ∀ g ∈ windTests f hL, F.moved2 g ≤ ε) :
    Real.sqrt (Fintype.card R) * (windK * F.switch1 - (1 + 8*windK)*ε) ≤
      F.gwidth (wind f) := by
  classical
  have : Nonempty X := Nonempty.map f.symm inferInstance
  obtain ⟨x, hx, hi⟩ := Walsh.switch_width (card_code f) hf.l1
  have hw : F.switch1 ≤ 3 * F.width x + 8 * ε :=
    hi.trans (by
      gcongr
      exact (moved1_le_moved2 hf _).trans (hm _ (by simp [windTests])))
  let p := (two_codes f hL).choose
  let g := MatIso.ofEquiv p
  let r := Real.sqrt (Fintype.card R)
  have hr := Real.sqrt_nonneg (Fintype.card R)
  have h1 : (g.act F).gwidth (wind f) - F.gwidth (wind f) ≤ 2*r*ε := by
    have i := abs_sub_gwidth hf (hf.act g) (wind f) hr (fun i => by
      rw [var_wind, Real.sq_sqrt (by positivity)])
    exact ((neg_le_neg_iff.mp (by rw [neg_sub]; exact (abs_le.mp i).1))).trans
      (mul_le_mul_of_nonneg_left (hm g (by simp [windTests, g, p])) (by positivity))
  have h2 := (gwidth_mono hf (inc_comparison f hL x hx)).trans (gwidth_cat_le hf ..)
  rw [gwidth_pull_perm, gwidth_scale, gwidth_oneCol hf, abs_of_nonneg (by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_left hw (mul_nonneg hr absMean_pos.le)
  unfold windK
  linarith only [h1, h2, h3]

/-- Tolerances converting definite switch to definite width. -/
theorem wind_tolerances {s : ℝ} (hs : 0 < s) (H : ℝ) :
    ∃ δ > 0, ∃ κ > 0, ∀ z ≥ 0, s^2 ≤ (H - -H)*z →
      κ ≤ windK * z - (1+8*windK)*δ := by
  have hk := windK_pos
  let B := max (H - -H) 1
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let κ := windK * (s^2/B) / 2
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ / (1+8*windK), by positivity, κ, hκ, fun z hz h => ?_⟩
  rw [mul_div_cancel₀ _ (by positivity : 1+8*windK ≠ 0)]
  have h1 : s^2/B ≤ z :=
    (div_le_iff₀' hb).mpr (h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hz))
  unfold κ
  linarith [mul_le_mul_of_nonneg_left h1 hk.le]

end OAI.NumberTheory.Langlands.Separation
