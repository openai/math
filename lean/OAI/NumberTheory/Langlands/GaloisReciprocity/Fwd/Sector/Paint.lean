module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.ForwardCore
public import OAI.Probability.Langlands.LawLimit

/-!
# Budgets by layer laws
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Sector

namespace Paint

open Probability.Langlands

variable {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
    {X : Type} [MeasurableSpace X] (w : Paint r X)

instance (x : A) : IsFiniteMeasure (w.mass x) where
  measure_univ_lt_top := by rw [w.total]; exact ENNReal.ofReal_lt_top

theorem total' (x : A) : (w.mass x).real univ = r.cut x :=
  (congrArg _ (w.total x)).trans
    (ENNReal.toReal_ofReal ((show 0 ≤ r.cut ⊥ from r.bot.ge).trans (r.strict.monotone bot_le)))

theorem mass_bot : w.mass ⊥ = 0 := by
  rw [← Measure.measure_univ_eq_zero,w.total,r.bot, ENNReal.ofReal_zero]

instance : IsProbabilityMeasure (w.mass ⊤) where
  measure_univ := by rw [w.total,r.top, ENNReal.ofReal_one]


theorem real (l : Layer A) {s} (hs : MeasurableSet s) :
    (w.law l).real s = r.slope (fun x => (w.mass x).real s) l := by
  have h := w.mono l.lt.le
  rw [Measure.real,law,Measure.smul_apply, Measure.sub_apply hs h, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr (r.width_pos l)).le,
    ENNReal.toReal_sub_of_le (h s) (measure_ne_top _ _), ← div_eq_inv_mul]
  rfl

instance (l : Layer A) : IsProbabilityMeasure (w.law l) where
  measure_univ := by
    rw [law, Measure.smul_apply, Measure.sub_apply .univ (w.mono l.lt.le), w.total, w.total,
      ← ENNReal.ofReal_sub _ ((show 0 ≤ r.cut ⊥ from r.bot.ge).trans (r.strict.monotone bot_le)),
      smul_eq_mul]
    change _ * ENNReal.ofReal (r.width l) = 1
    rw [← ENNReal.ofReal_mul (inv_pos.mpr (r.width_pos l)).le, inv_mul_cancel₀ (r.width_pos l).ne',
      ENNReal.ofReal_one]

theorem test {s} (hs : MeasurableSet s) : r.Test (fun x => (w.mass x).real s) := by
  intro l
  rw [← w.real l hs]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem budget {s} (hs : MeasurableSet s) :
    r.Budget (fun l => (w.law l).real s) ((w.mass ⊤).real s) :=
  ⟨_, fun l => (w.real l hs).le, sub_le_self _ measureReal_nonneg⟩

theorem integrable (l : Layer A) {f : X → ℝ} (hf : Integrable f (w.mass ⊤)) :
    Integrable f (w.law l) :=
  (hf.mono_measure (Measure.sub_le.trans (w.mono le_top))).smul_measure ENNReal.ofReal_ne_top

theorem integral (l : Layer A) {f : X → ℝ} (hf : Integrable f (w.mass ⊤)) :
    (∫ x, f x ∂w.law l) = r.slope (fun j => ∫ x, f x ∂w.mass j) l := by
  have h := integral_add_measure (hf.mono_measure
    (Measure.sub_le (μ := w.mass l.hi) (ν := w.mass l.lo) |>.trans (w.mono le_top)))
      (hf.mono_measure (w.mono (le_top (a := l.lo))))
  rw [Measure.sub_add_cancel_of_le (w.mono l.lt.le)] at h
  rw [law, integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr (r.width_pos l)).le,
    smul_eq_mul, Ruler.slope,h,add_sub_cancel_right,div_eq_inv_mul]

theorem budget_integral {f : X → ℝ} (hf : Integrable f (w.mass ⊤)) :
    r.Budget (fun l => ∫ x, f x ∂w.law l) (∫ x, f x ∂w.mass ⊤) := by
  refine ⟨_, fun l => (w.integral l hf).le, ?_⟩
  rw [w.mass_bot,integral_zero_measure,sub_zero]

theorem law_ae (l : Layer A) {p : X → Prop} (h : ∀ᵐ x ∂w.mass ⊤, p x) :
    ∀ᵐ x ∂w.law l, p x := by
  rw [law, ae_iff, Measure.smul_apply, smul_eq_mul]
  exact mul_eq_zero_of_right _ (le_bot_iff.mp
    (((Measure.sub_le.trans (w.mono le_top)) _).trans_eq (ae_iff.mp h)))


variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

theorem open_lower {ι : Type*} {μ : ι → Measure X} {ν : Measure X}
    {f : Filter ι} [f.NeBot] (h : LawLimit μ f ν) {s}
    (hs : IsOpen s) {b : ℝ} (hb : b < ν.real s) :
    ∀ᶠ i in f, b < (μ i).real s := by
  rcases lt_or_ge b 0 with hn | hn
  · exact .of_forall fun _ => hn.trans_le measureReal_nonneg
  have := h.prob
  have g := ((ENNReal.ofReal_lt_iff_lt_toReal hn (measure_ne_top _ _)).mpr hb).trans_le
    (h.le_liminf hs)
  filter_upwards [eventually_lt_of_lt_liminf g,h.eventually_prob] with i hi pi
  exact (ENNReal.ofReal_lt_iff_lt_toReal hn (measure_ne_top _ _)).mp hi

theorem budget_limit {ι : Type*} {U : Ultrafilter ι} (w : ι → Paint r X)
    {τ : Layer A → Measure X}
    (lim : ∀ l, LawLimit (fun i => (w i).law l) U (τ l))
    {s} (hs : IsOpen s) {b : ℝ}
    (bd : ∀ᶠ i in (U : Filter ι), ((w i).mass ⊤).real s ≤ b) :
    r.Budget (fun l => (τ l).real s) b := by
  have one x : ∃ z, Tendsto (fun i => ((w i).mass x).real s) U (𝓝 z) := by
    obtain ⟨z,_,hz⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1)
      |>.ultrafilter_le_nhds (U.map (fun i => ((w i).mass x).real s))
        (le_principal_iff.mpr (show ∀ᶠ i in (U : Filter ι), ((w i).mass x).real s ∈ Icc (0:ℝ) 1 from
          .of_forall fun i => ⟨measureReal_nonneg,
            (ENNReal.toReal_mono (measure_ne_top _ _) ((w i).mono le_top s)).trans measureReal_le_one⟩))
    exact ⟨z,hz⟩
  choose f hf using one
  refine ⟨f, fun l => ?_, (sub_le_self _ (ge_of_tendsto (hf _) (.of_forall
    fun _ => measureReal_nonneg))).trans (le_of_tendsto (hf _) bd)⟩
  have t : Tendsto (fun i => ((w i).law l).real s) U (𝓝 (r.slope f l)) :=
    (((hf l.hi).sub (hf l.lo)).div_const (r.width l)).congr
      (fun i => ((w i).real _ hs.measurableSet).symm)
  by_contra! h
  obtain ⟨_,a,c⟩ := exists_between h
  obtain ⟨_,lo,hi⟩ := ((open_lower (lim l) hs c).and (t.eventually_lt_const a)).exists
  exact lo.not_gt hi

end Paint
end Sector
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
