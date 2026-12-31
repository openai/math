module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Mixing two melodies

Two nondecreasing marginal curves starting at zero on nonpositive inputs.
Their convolution keeps ordered differences, because marginally
the kernel difference is nonnegative. We also record continuity estimates
in terms of primitives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MeasureTheory Set Filter

structure Melody where
  pitch : ℝ → ℝ
  mono : Monotone pitch
  first {x} : x ≤ 0 → pitch x = 0

namespace Melody

variable (f g : Melody)

lemma nonneg (x) : 0 ≤ f.pitch x := by
  rcases le_total x 0 with hx | hx
  · exact (f.first hx).ge
  · exact (f.first le_rfl).symm.trans_le (f.mono hx)

def tune (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f.pitch t

def duo (h : ℝ) : ℝ := ∫ t in (0:ℝ)..h, f.pitch t * g.pitch (h-t)

lemma duo_comm (h : ℝ) : f.duo g h = g.duo f h := by
  simpa [duo, mul_comm] using intervalIntegral.integral_comp_sub_left
    (a := 0) (b := h) (fun t => g.pitch t * f.pitch (h-t)) h

def rest (a : ℝ) (ha : 0 ≤ a) : Melody where
  pitch x := if x ≤ 0 then 0 else a
  mono := by intro x y h; dsimp; split_ifs <;> linarith
  first := fun hx => ite_eq_left hx

/-- Delay to reach a note, truncated at `b`. -/
def delay (b y : ℝ) := sInf (insert b {x | y < f.pitch x})

variable {f} {b y : ℝ}

lemma le_delay {x} (hx : x ≤ b) (hp : f.pitch x ≤ y) :
    x ≤ f.delay b y := by
  refine le_csInf ⟨_, mem_insert _ _⟩ ?_
  rintro a (rfl | hy)
  · exact hx
  · exact le_of_not_ge (fun h => not_le_of_gt hy ((f.mono h).trans hp))

lemma delay_nonneg (hb : 0 ≤ b) (hy : 0 ≤ y) :
    0 ≤ f.delay b y :=
  le_delay hb ((f.first le_rfl).trans_le hy)

lemma delay_le (hy : 0 ≤ y) {x} (hx : y < f.pitch x) :
    f.delay b y ≤ x := by
  refine csInf_le (s := insert b {x | y < f.pitch x}) ?_ (mem_insert_of_mem _ hx)
  refine ⟨min b 0, ?_⟩
  rintro a (rfl | h)
  · exact min_le_left ..
  · apply min_le_of_right_le
    by_contra! hh
    exact (not_lt_of_ge ((f.first hh.le).trans_le hy)) h

variable (f)

lemma tune_nonpos {x} (hx : x ≤ 0) : f.tune x = 0 := by
  rw [tune, intervalIntegral.integral_of_ge hx,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) (fun _ ht => f.first ht.2)]
  simp

lemma duo_nonpos {x} (hx : x ≤ 0) : f.duo g x = 0 := by
  rw [duo, intervalIntegral.integral_of_ge hx,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) (fun _ ht => by rw [f.first ht.2, zero_mul])]
  simp

variable {h : ℝ}

private def net (h t y : ℝ) : ℝ :=
  if y < g.pitch (h-t) then f.pitch t else 0

private lemma left (hb : h ≤ b) (t) (ht : 0 ≤ t) :
    ∫ y in Ioc 0 (g.pitch b), f.net g h t y = f.pitch t * g.pitch (h-t) := by
  unfold net
  change ∫ y in Ioc _ _, (Iio (g.pitch (h-t))).indicator (fun _ => f.pitch t) y = _
  rw [setIntegral_indicator measurableSet_Iio]
  have e : Ioc 0 (g.pitch b) ∩ Iio (g.pitch (h-t)) = Ioo 0 (g.pitch (h-t)) := by
    ext
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans (g.mono (by linarith))⟩, h.2⟩⟩
  rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (g.nonneg _)]
  simp [mul_comm]

private lemma right (hh : 0 ≤ h) (hb : h ≤ b) (hy : 0 ≤ y) :
    ∫ t in Ioc 0 h, f.net g h t y = f.tune (h - g.delay b y) := by
  let z := h - g.delay b y
  have zh : z ≤ h := sub_le_self _ (delay_nonneg (hh.trans hb) hy)
  trans ∫ t in Ioc 0 h, (Iic z).indicator f.pitch t
  · apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ z by simp [ae_iff]] with t ht ht'
    rcases ht.lt_or_gt with ht | ht
    · have htlt : g.delay b y < h - t := by unfold z at ht; linarith
      have e : y < g.pitch (h-t) := lt_of_not_ge fun h => htlt.not_ge
        (le_delay ((sub_le_self _ ht'.1.le).trans hb) h)
      rw [net, ite_eq_left e, indicator_of_mem (mem_Iic.mpr ht.le)]
    · have htlt : h - t < g.delay b y := by unfold z at ht; linarith
      rw [net, ite_eq_right (fun h => htlt.not_ge (delay_le hy h)), indicator_of_notMem (show t ∉ Iic z from ht.not_ge)]
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right zh]
  rcases le_total z 0 with hz | hz
  · rw [tune_nonpos _ hz, Ioc_eq_empty_of_le hz, setIntegral_empty]
  rw [← intervalIntegral.integral_of_le hz]
  rfl

private lemma net_integrable :
    Integrable (Function.uncurry (f.net g h))
      ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Ioc 0 (g.pitch b)))) := by
  have fi : Integrable f.pitch (volume.restrict (Ioc 0 h)) :=
    f.mono.intervalIntegrable.1
  exact (fi.comp_fst _).indicator
    (measurableSet_lt measurable_snd
      (g.mono.measurable.comp (measurable_const (a := h) |>.sub measurable_fst)))

lemma delay_formula (hb : 0 ≤ b) (hh : h ≤ b) :
    f.duo g h = ∫ y in Ioc 0 (g.pitch b), f.tune (h - g.delay b y) := by
  rcases le_total h 0 with ht | ht
  · rw [duo_nonpos _ _ ht, setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ => 0) (fun _ hy => f.tune_nonpos
        (sub_nonpos.mpr (ht.trans (delay_nonneg hb hy.1.le))))]
    simp
  calc
    _ = ∫ t in Ioc 0 h, ∫ y in Ioc 0 (g.pitch b), f.net g h t y := by
          rw [duo, intervalIntegral.integral_of_le ht]
          exact setIntegral_congr_fun measurableSet_Ioc (fun t hy => (f.left g hh t hy.1.le).symm)
    _ = _ := by
          rw [integral_integral_swap (net_integrable ..)]
          exact setIntegral_congr_fun measurableSet_Ioc (fun _ hy => f.right g ht hh hy.1.le)

lemma delay_integrable (hb : 0 ≤ b) (hh : h ≤ b) :
    IntegrableOn (fun y => f.tune (h - g.delay b y)) (Ioc 0 (g.pitch b)) := by
  rcases le_total h 0 with ht | ht
  · exact (integrable_const 0).congr (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun _ hy => (f.tune_nonpos (sub_nonpos.mpr (ht.trans (delay_nonneg hb hy.1.le)))).symm))
  exact (f.net_integrable g).integral_prod_right.congr
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun _ hy => f.right g ht hh hy.1.le))

variable {f F : Melody} {c ε : ℝ}

lemma duo_bound (hb : 0 ≤ b) (hh : h ≤ b)
    (hw : ∀ t, t ≤ h → f.tune t - F.tune t ≤ ε) :
    f.duo g h - F.duo g h ≤ g.pitch b * ε := by
  rw [f.delay_formula g hb hh, F.delay_formula g hb hh,
    ← integral_sub (f.delay_integrable g hb hh) (F.delay_integrable g hb hh)]
  calc
    _ ≤ ∫ _ in Ioc 0 (g.pitch b), ε :=
          integral_mono_ae ((f.delay_integrable g hb hh).sub (F.delay_integrable g hb hh))
            (integrable_const ε) (ae_restrict_of_forall_mem measurableSet_Ioc
              (fun _ hy => hw _ (sub_le_self _ (delay_nonneg hb hy.1.le))))
    _ = _ := by rw [← intervalIntegral.integral_of_le (g.nonneg b)]; simp

lemma duo_bound_abs (hb : 0 ≤ b) (hh : h ≤ b)
    (hw : ∀ t, t ≤ h → |f.tune t - F.tune t| ≤ ε) :
    |f.duo g h - F.duo g h| ≤ g.pitch b * ε := by
  rw [abs_sub_le_iff]
  exact ⟨duo_bound g hb hh (fun t ht => (abs_sub_le_iff.mp (hw t ht)).1),
    duo_bound g hb hh (fun t ht => (abs_sub_le_iff.mp (hw t ht)).2)⟩

/-- Through all left shifts of our fee interval. -/
lemma duo_inc (hc : c ≤ h)
    (hw : ∀ d : ℝ, 0 ≤ d →
      f.tune (h-d) - f.tune (c-d) ≤ F.tune (h-d) - F.tune (c-d)) :
    f.duo g h - f.duo g c ≤ F.duo g h - F.duo g c := by
  have hb := le_max_right h (0:ℝ)
  have hh := le_max_left h 0
  have cb := hc.trans hh
  rw [f.delay_formula g hb hh, F.delay_formula g hb hh, f.delay_formula g hb cb, F.delay_formula g hb cb,
    ← integral_sub (f.delay_integrable g hb hh) (f.delay_integrable g hb cb),
    ← integral_sub (F.delay_integrable g hb hh) (F.delay_integrable g hb cb)]
  exact integral_mono_ae ((f.delay_integrable g hb hh).sub (f.delay_integrable g hb cb))
    ((F.delay_integrable g hb hh).sub (F.delay_integrable g hb cb))
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun _ hy => hw _ (delay_nonneg hb hy.1.le)))

lemma tune_mono (f : Melody) : Monotone f.tune := by
  intro x y hxy
  rw [tune, tune, ← sub_nonneg,
    intervalIntegral.integral_interval_sub_left f.mono.intervalIntegrable f.mono.intervalIntegrable]
  exact intervalIntegral.integral_nonneg hxy (fun t _ => f.nonneg t)

lemma tune_rest (a : ℝ) (ha : 0 ≤ a) (h : ℝ) :
    (rest a ha).tune h = max h 0 * a := by
  rcases le_total h 0 with hx|hx
  · rw [tune_nonpos _ hx, max_eq_right hx, zero_mul]
  rw [tune, max_eq_left hx, intervalIntegral.integral_of_le hx,
    setIntegral_congr_fun measurableSet_Ioc (f := (rest a ha).pitch) (g := fun _ => a) (fun _ ht => ite_eq_right ht.1.not_ge),
    ← intervalIntegral.integral_of_le hx]
  simp

lemma duo_rest (a : ℝ) (ha : 0 ≤ a) (h : ℝ) :
    (rest a ha).duo g h = a * g.tune h := by
  rcases le_total h 0 with hx|hx
  · rw [duo_nonpos _ _ hx, tune_nonpos _ hx, mul_zero]
  rw [duo_comm, duo, tune, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp [rest]
  rw [ite_eq_right (sub_pos.mpr ht.2).not_ge, mul_comm]

end Melody

end OAI.NumberTheory.Langlands.LatticeModifications
