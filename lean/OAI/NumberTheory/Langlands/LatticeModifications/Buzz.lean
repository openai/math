module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RawPrice

/-!
# Numerical buzz budgets

Buzz controls Gaussian difference variance in the horizontal
arithmetic detector readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Real

namespace Micro

def buzz (m : Micro) : ℝ := exp (-(m.lg ^ (1.5 : ℝ)))

theorem buzz_pos (m : Micro) : 0 < m.buzz := exp_pos _

positivity_by Micro.buzz _ using buzz_pos

theorem buzz_le_one (m : Micro) : m.buzz ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem small_buzz (n : ℕ) :
    ∀ᶠ m in comap M atTop, m.buzz * m.M ^ n ≤ 1 := by
  have l : Tendsto lg (comap M atTop) atTop :=
    tendsto_log_atTop.comp tendsto_comap
  filter_upwards [l.eventually (eventually_ge_atTop ((n:ℝ)^2))] with m hm
  have h := Real.le_sqrt_of_sq_le (show (n:ℝ)^2 ≤ m.lg from hm)
  rw [buzz, ← m.exp_lg, ← exp_nat_mul, ← exp_add]
  apply exp_le_one_iff.mpr
  rw [neg_add_nonpos_iff]
  calc
    _ ≤ √m.lg * m.lg := by gcongr
    _ = _ := by
      rw [sqrt_eq_rpow]
      nth_rw 2 [← rpow_one m.lg]
      rw [← Real.rpow_add m.lg_pos]
      norm_num

end Micro

namespace Rates

open Compression

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c} {R : Reel c}

theorem rawCap_le_M (m : Micro) : rawCap m ≤ m.M := by
  rw [rawCap, ← m.exp_lg, exp_le_exp, sqrt_le_iff]
  exact ⟨m.lg_pos.le, le_self_pow₀ m.lg_gt.le (by decide)⟩

theorem cap_le_zoom_M {s : ℝ} (hs : 1 < s) : cap s ≤ (Ink.zoom s).M := by
  rw [← (Ink.zoom s).exp_lg, Ink.zoom_lg hs]
  exact exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hs.le (by norm_num))

namespace Band

/-- Buzz size constraints on a pricing band. -/
structure BuzzOK (b : Band h R) (m : Micro) (B k : ℝ) : Prop where
  pos : 0 < B
  size : B ≤ b.zoom.M
  total : R.total m ≤ B
  ripe j : RipeAt b.zoom k (b.msg j)

variable {b : Band h R} {m : Micro} {B k : ℝ}

private theorem buzz_total (g : R.Groups) (a : Option g.Color) :
    (∑ j : g.Part a, (R.rate j.val.1 : ℝ)) * workerClock m ≤ R.total m := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ j : g.Part a, R.wt m j.val.1 := Finset.sum_congr rfl fun _ _ => by
      unfold Reel.wt workerClock
      ring
    _ ≤ _ := by
      unfold Reel.total
      rw [← Finset.sum_subtype (s := Finset.univ.filter (fun j : R.Slot => g.group j = a))
          (p := fun j => g.group j = a) (by simp) (fun j => R.wt m j.1)]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros; positivity


theorem BuzzOK.error (p : b.BuzzOK m B k)
    (s : b.zoom.buzz * b.zoom.M ^ 51 ≤ 1)
    (g : R.Groups) (a : Option g.Color) :
    (∑ j : g.Part a, b.zoom.buzz * R.rate j.val.1) ≤ 1/B^50 / workerClock m := by
  rw [← Finset.mul_sum, le_div_iff₀ (workerClock_pos m),
    le_div_iff₀ (pow_pos p.pos 50), mul_assoc b.zoom.buzz]
  have p' := (buzz_total (m := m) g a).trans p.total
  have hp := p.pos
  calc
    _ ≤ b.zoom.buzz * B * B^50 := by
      gcongr
    _ = b.zoom.buzz * B^51 := by ring
    _ ≤ _ := le_trans (by gcongr; exact p.size) s

end Band

variable [Fintype Leg] {t : Tuner} {m : Micro} {w : Stock m} {k : Hire w R} {g : R.Groups}

lemma Hire.RawFits.buzz (p : k.RawFits g)
    (ripe : ∀ l r, Ripe m (h.msg t m l r)) :
    (k.raw t h).BuzzOK m (rawCap m) m.coarse where
  pos := rawCap_pos m
  size := rawCap_le_M m
  total := p.total
  ripe _ := ripe _ _

lemma Setup.Fits.buzz {K : LabelKit} {A : RateAtlas K}
    {s k : ℝ} {f : Setup A t h s} (p : f.Fits)
    (ripe : ∀ j, RipeAt (Ink.zoom s) k (f.msg j)) :
    f.band.BuzzOK f.m (cap s) k where
  pos := cap_pos s
  size := cap_le_zoom_M p.size.budget.one_lt
  total := p.size.total
  ripe := ripe

end OAI.NumberTheory.Langlands.LatticeModifications.Rates


namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real ProbabilityTheory Filter

/-!
### Ordinary leaf budgets

Here we use the notable luxury that `Terrain` has *zero* reference
scores. Thus the nominal price of a single-leaf query is a tail at
the exact peak. At the available flutter budget the
difference tail is negligible even at a one-over-peak shift.
-/

open _root_.OAI.NumberTheory.Langlands.Normal

/-- Tail for possible detector reading errors. -/
theorem narrow_noise {p : ℝ} (hp : 1 ≤ p)
    {v : NNReal} (h : (v : ℝ) * p ^ 6 ≤ 1) :
    (gaussianReal 0 v).real (Set.Ici p⁻¹) ≤ leading p / p := by
  have pp : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne v 0 with hv|hv
  · simpa [hv,MeasureTheory.measureReal_def,(inv_pos.mpr pp).not_ge] using
      (div_pos (leading_pos pp) pp).le
  have pv : 0 < (v:ℝ) := by positivity
  have z : p^2 ≤ p⁻¹ / √v := by
    rw [le_div_iff₀ (by positivity), inv_eq_one_div, le_div_iff₀ pp,
      ← sq_le_sq₀ (by positivity) zero_le_one]
    rw [one_pow, mul_pow, mul_pow, sq_sqrt pv.le]
    exact le_trans (le_of_eq (by ring)) h
  have g := gaussian_sq_Ici (s := √v) (by positivity) p⁻¹
  rw [sq_sqrt pv.le,Real.toNNReal_coe] at g
  rw [g]
  apply (tail_le_leading (by positivity)).trans
  rw [leading, leading, div_div, ← sq]
  unfold density
  gcongr
  exact le_trans (le_self_pow₀ hp (by decide)) z


namespace Micro

variable (m : Micro)

private theorem surplus (a : ℝ) (ha : 0 ≤ a) (k : ℝ) (hk : 0 ≤ k)
    {b t : ℝ} (ht : 0 ≤ t)
    (h : |b - t * exp (-a)| ≤ k * (t * exp (-a))) :
    t - b ≤ (a + k) * t := by
  have : t - b = (t - t * exp (-a)) + (t * exp (-a) - b) := by ring
  rw [this, add_mul]
  apply add_le_add
  · rw [mul_comm, ← one_sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-a)]) ht
  · rw [← neg_sub]
    refine (abs_le'.mp h).2.trans ?_
    have : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht this) hk

theorem peak_ge_one_always : 1 ≤ m.peak :=
  one_le_mul_of_one_le_of_one_le
    ((one_le_exp zero_le_one).trans m.gt.le) (one_le_pow₀ m.lg_gt.le)

theorem leafTail_zero_bound : m.leafTail 0 ≤ m.tail := by
  rw [leafTail_eq_normal,add_zero, sq, mul_self_div_self, tail_eq_leading]
  exact tail_le_leading m.peak_pos


structure Whisper : Prop where
  loud : m.buzz * m.M^51 ≤ 1
  soft : m.buzz * m.peak ^ 8 ≤ 1
  tail : m.tail - m.leafTail (m.peak⁻¹ + m.peak⁻¹) ≤ (3 * m.peak⁻¹) * m.tail

theorem whispers : ∀ᶠ m in comap M atTop, Whisper m := by
  filter_upwards [small_buzz 51, small_buzz (31*8), mills 2] with m a b c
  refine ⟨a,le_trans ?_ b,?_⟩
  · have : m.peak ≤ m.M^31 := by
      rw [peak,nu,pow_succ' _ 30]
      gcongr
      exact log_le_self m.M_pos.le
    rw [pow_mul]
    gcongr
  · have : m.peak⁻¹ + m.peak⁻¹ ≤ 2 := by
      linarith [inv_le_one_of_one_le₀ m.peak_ge_one_always]
    rw [← abs_of_nonneg (by positivity : 0 ≤ m.peak⁻¹ + m.peak⁻¹)] at this
    exact (surplus _ (by positivity) _ (by positivity) m.tail_pos.le (c _ this)).trans_eq (by ring)

end Micro

namespace Vibe

open EN
variable {K : LabelKit} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {R : RateAtlas K} {G : Geo K} {h : Chassis c} {m : Micro}
  {l : m.Leaf} {v : Vibe R G h m l} {x : Chip}

theorem Taut.buzz (t : v.Taut x) (hp : ∀ r, 1 ≤ (v.row r).variance) :
    (m.M^2)^2 * x.leafAmp m l ^ 2 * (∑ r, m.buzz * h.rate x m l r)
      ≤ m.buzz * m.peak ^ 2 := by
  rw [← t.voltage]
  change _ ≤ m.buzz * ((m.M^2)^2 * (v.leaf x).variance)
  have hw : x.leafAmp m l ^ 2 * (∑ r, (h.rate x m l r : ℝ)) ≤ (v.rowPart x).variance := by
    rw [rowPart_variance, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [rowBeam_variance]
    gcongr
    exact le_mul_of_one_le_right (h.rate ..).prop.le (hp r)
  have hw' := hw.trans
    (show (v.rowPart x).variance ≤ (v.leaf x).variance by
      rw [leaf_variance]
      exact le_add_of_nonneg_left (v.pilotBeam x).variance_nonneg)
  rw [← Finset.mul_sum]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw' (by positivity)) m.buzz_pos.le)

end Vibe
end OAI.NumberTheory.Langlands.LatticeModifications
