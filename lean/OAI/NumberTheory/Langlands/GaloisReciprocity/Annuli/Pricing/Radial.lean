module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Taper
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Tariff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Track

/-!
# Radial piece selector and calibration
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands Digit Real MeasureTheory _root_.Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing

open Play

namespace Grid

variable {p : ℕ} (g : Grid p)

/-- A radial breakpoint. -/
def cut (j) := log (g.price j) - logP p

lemma cut_strict : StrictMono g.cut := fun _ _ h =>
  sub_lt_sub_right (log_lt_log (g.pos _) (g.strict h)) _

def slice (i : g.Piece) := Set.Ioc (g.cut i) (g.cut (i.val + 1))

lemma mem {i} {u} :
    u ∈ g.slice i ↔ exp u * p ∈ Set.Ioc (g.price i) (g.price (i.val + 1)) := by
  rw [slice, Set.mem_Ioc, cut, cut, sub_lt_iff_lt_add, le_sub_iff_add_le,
    log_lt_iff_lt_exp (g.pos _), le_log_iff_exp_le (g.pos _), exp_add, logP, exp_log g.pp]
  rfl

lemma unique {i j} {u} (h : u ∈ g.slice i) (k : u ∈ g.slice j) : i = j := by
  have := g.cut_strict.lt_iff_lt.mp (h.1.trans_le k.2)
  have := g.cut_strict.lt_iff_lt.mp (k.1.trans_le h.2)
  exact Subtype.ext (by omega)

lemma within (i) : g.slice i ⊆ slit p := by
  apply Set.Ioc_subset_Ioc
  · simpa [cut, g.init] using g.cut_strict.monotone i.prop.1
  · simpa [cut, g.lap, logP] using g.cut_strict.monotone (Int.add_one_le_of_lt i.prop.2)

lemma pick (u) : ∃ i, u ∈ slit p → u ∈ g.slice i := by
  by_cases hu : u ∈ slit p
  · obtain ⟨j, h, k⟩ := g.cover (mul_pos (exp_pos u) g.pp)
    refine ⟨⟨j, ?_, ?_⟩, fun _ => (g.mem).mpr ⟨h, k⟩⟩
    · suffices 0 < j + 1 by omega
      apply g.strict.lt_iff_lt.mp
      rw [g.init]
      apply lt_of_lt_of_le _ k
      rw [←div_lt_iff₀ g.pp, one_div, ←log_lt_iff_lt_exp (inv_pos.mpr g.pp), log_inv]
      exact hu.1
    · apply g.strict.lt_iff_lt.mp
      rw [g.lap]
      exact h.trans_le (mul_le_of_le_one_left g.pp.le (exp_le_one_iff.mpr hu.2))
  · exact ⟨g.res 0, fun h => (hu h).elim⟩

def pie (u) := (g.pick u).choose

lemma spec {u} (hu : u ∈ slit p) : u ∈ g.slice (g.pie u) := (g.pick u).choose_spec hu

lemma pie_step : StepOn g.pie (slit p) := by
  have h : StepOn (fun u i => u ∈ g.slice i) (slit p) := StepOn.pi (fun _ => StepOn.mem_Ioc ..)
  exact h.of_fiber fun x hx y hy e => g.unique ((congrFun e _).mp (g.spec hx)) (g.spec hy)

lemma pie_ok (f : g.Piece → ℝ) : OK p (fun u => f (g.pie u)) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => |f i|)).bddAbove
  refine ⟨?_, C, fun u _ => hC (Set.mem_range_self _)⟩
  let z i := (g.slice i).indicator (fun _ => f i)
  have hz : Measurable (fun u => ∑ i, z i u) :=
    Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc
  refine hz.aemeasurable.congr ?_
  filter_upwards [ae_slit] with u hu
  rw [Finset.sum_eq_single (g.pie u)]
  · exact Set.indicator_of_mem (g.spec hu) _
  · exact fun _ _ h => Set.indicator_of_notMem (fun k => h (g.unique k (g.spec hu))) _
  · simp

lemma size (j) : (μ p).real (g.slice (g.res j)) ≤ g.gap j / g.price j := by
  rw [←g.gap_res]
  generalize g.res j = i
  rw [measureReal_def, μ, Measure.restrict_apply (show MeasurableSet (g.slice i) from measurableSet_Ioc), Set.inter_eq_self_of_subset_left
    (g.within i), slice, volume_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (g.cut_strict.monotone (by omega)))]
  rw [cut, cut, sub_sub_sub_cancel_right, ←log_div (g.pos _).ne' (g.pos _).ne',
    gap, sub_div, div_self (g.pos _).ne']
  exact log_le_sub_one_of_pos (div_pos (g.pos _) (g.pos _))

lemma ratio {u} (hu : u ∈ slit p) :
    exp u * p / (g.mid (g.pie u)) ∈ Set.Icc (1 / g.r) g.r := by
  obtain ⟨l, h⟩ := g.mem.mp (g.spec hu)
  set i := g.pie u
  constructor
  · rw [div_le_div_iff₀ g.rp (g.mid_pos i), one_mul]
    exact (g.right i).le.trans ((g.bound i).trans (mul_le_mul_of_nonneg_right l.le g.rp.le))
  · rw [div_le_iff₀' (g.mid_pos i)]
    exact h.trans ((g.bound i).trans (mul_le_mul_of_nonneg_right (g.left i).le g.rp.le))

end Grid

/-- Amplitude denominator. -/
def rawDen (p n : ℕ) (w q : ℝ) := √(2 * w * logP p * n * q)

/-- Complete calibrated pricing controls. -/
structure Dial (p n : ℕ) where
  g : Grid p
  t : Taper
  T : Tariff
  w : ℝ
  σ : ℝ
  k : ℤ
  clear : g.Clear t.toApron
  wp : 0 < w
  sp : 0 < σ
  np : 0 < n
  tuned : t.D * (logP p * rawDen p n w T.q / σ) * p ^ k ∈
    Set.Icc (1 / g.r ^ 3) (1 / g.r ^ 2)

namespace Dial

variable {p n : ℕ} [Fact p.Prime] (d : Dial p n)

def R := rawDen p n d.w d.T.q

lemma inside : 0 < 2 * d.w * logP p * n * d.T.q := by
  have := d.wp
  have := d.np
  have := d.T.pos
  have := logP_pos p
  positivity

lemma rp : 0 < d.R := sqrt_pos_of_pos d.inside
lemma rsq : d.R ^ 2 = 2 * d.w * logP p * n * d.T.q := sq_sqrt d.inside.le

def factor (u) := d.g.factor (d.g.pie u) d.k

def X (u) := d.factor u * logP p * exp u / d.σ

omit [Fact p.Prime] in lemma fp (u) : 0 < d.factor u := d.g.factor_pos ..
lemma xp (u) : 0 < d.X u :=
  div_pos (mul_pos (mul_pos (d.fp _) (logP_pos _)) (exp_pos _)) d.sp

omit [Fact p.Prime] in lemma ok : OK p d.X := by
  unfold X
  simp only [div_eq_mul_inv]
  exact (((d.g.pie_ok (fun i => d.g.factor i d.k)).mul (.const _)).mul .exp).mul (.const _)

omit [Fact p.Prime] in lemma calibrate {u} (hu : u ∈ slit p) :
    d.R * d.X u * d.t.D ∈ Set.Icc (1 / d.g.r ^ 4) (1 / d.g.r) := by
  have := d.g.rp
  have e : d.R * d.X u * d.t.D =
      d.t.D * (logP p * rawDen p n d.w d.T.q / d.σ) * p ^ d.k *
        (exp u * p / d.g.mid (d.g.pie u)) := by
    rw [X, R, factor, Grid.factor, zpow_add_one₀ d.g.pp.ne']
    ring
  rw [e]
  obtain ⟨l, h⟩ := d.tuned
  obtain ⟨a, b⟩ := d.g.ratio hu
  constructor
  · refine le_trans ?_ (mul_le_mul l a (by positivity) (le_trans (by positivity) l))
    exact le_of_eq (by ring)
  · exact (mul_le_mul h b (le_trans (by positivity) a) (by positivity)).trans_eq
      (by field_simp)

omit [Fact p.Prime] in lemma signal {u} (hu : u ∈ slit p) :
    d.R * d.X u * d.t.D ≤ 1 :=
  (d.calibrate hu).2.trans ((div_le_one d.g.rp).mpr d.g.gt.le)

lemma rx {u} (hu : u ∈ slit p) : d.R * d.X u ≤ 1 :=
  (le_mul_of_one_le_right (mul_nonneg d.rp.le (d.xp _).le) d.t.large).trans (d.signal hu)

def J (j) := d.T.charge d.t.D (d.g.price j)
def bill (j u) := 2 * (logP p) ^ 2 * (d.factor u * d.g.gap j) * n *
    (d.factor u * d.g.price j * d.g.r) * d.J j
def density (j) := d.g.price j / d.g.r * d.J j / d.T.denom d.t.D p

section
omit [Fact p.Prime]
lemma jp (j) : 0 ≤ d.J j := d.T.charge_nonneg ..
lemma dp : 0 < d.T.denom d.t.D p := d.T.dp _ d.g d.t.dp
lemma bill_nonneg (j u) : 0 ≤ d.bill j u := by
  have := d.g.rp
  have := d.g.gap_pos j
  have := d.g.pos j
  have := d.fp u
  have := d.jp j
  unfold bill
  positivity
lemma density_nonneg (j) : 0 ≤ d.density j :=
  div_nonneg (mul_nonneg (div_nonneg (d.g.pos _).le d.g.rp.le) (d.jp _)) d.dp.le

end

lemma density_bound (j) {u} (hu : u ∈ slit p) :
    d.w * (d.bill j u * exp u ^ 2) / d.σ ^ 2 / (2 * d.g.gap j) ≤ d.density j := by
  have hr := d.g.rp
  have h : (d.R * d.X u * d.t.D * d.g.r) ^ 2 ≤ 1 :=
    pow_le_one₀ (by have := d.rp; have := d.xp u; have := d.t.dp; positivity)
      ((le_div_iff₀ hr).mp (d.calibrate hu).2)
  refine Eq.trans_le ?_ (mul_le_of_le_one_left (d.density_nonneg j) h)
  rw [mul_pow (_ * d.t.D), mul_pow (_ * d.X u), mul_pow d.R, d.rsq]
  unfold bill density X Tariff.denom logP
  have := d.g.gap_pos j
  have := d.sp
  have := d.t.dp
  have := d.T.pos
  have := log_pos d.g.pgt
  field_simp

lemma coupon (j) (e : ℝ → ℝ) (he : Integrable (fun u => e u * exp u ^2) (μ p))
    (h : ∀ u ∈ slit p, e u ≤ d.bill j u ∧ (d.g.pie u ≠ d.g.res j → e u ≤ 0)) :
    d.w * (∫ u, e u * exp u ^2 ∂μ p) / d.σ ^ 2 / (2 * d.g.gap j) ≤
      d.T.wallet d.t.D d.g j - d.T.wallet d.t.D d.g (j + 1) := by
  let S := d.g.slice (d.g.res j)
  have m : MeasurableSet S := measurableSet_Ioc
  have hw := d.wp
  have hp := d.g.gap_pos j
  apply le_trans (b:=∫ u, S.indicator (fun _ => d.density j) u ∂μ p)
  · rw [←integral_const_mul, ←integral_div, ←integral_div]
    refine integral_mono_ae (((he.const_mul _).div_const _).div_const _)
      ((integrable_const _).indicator m) ?_
    filter_upwards [ae_slit] with u hu
    by_cases k : u ∈ S
    · rw [Set.indicator_of_mem k]
      refine le_trans ?_ (d.density_bound j hu)
      gcongr
      exact (h u hu).1
    · rw [Set.indicator_of_notMem k]
      have neg := (h u hu).2 (fun a => k (by simpa only [S, a] using d.g.spec hu))
      exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hw.le (mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg _)))
        (sq_nonneg _)) (by positivity)
  · rw [integral_indicator m, setIntegral_const, smul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (d.g.size _) (d.density_nonneg j))
    refine Eq.trans_le ?_ (d.T.coupon _ d.g d.t.dp j)
    have := d.g.pos j
    unfold density J
    field_simp

end Dial

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing
