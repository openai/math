module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ruler.Typical
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Retention under typical layer selection

A paint has, along a typical configuration, a weak limit law of its
layers. For countably many prescribed events it also has eventwise
convergence there. This is because small-probability exceptions (in
inner regularity estimates) stay small. Second moments retained.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Ruler
open scoped Classical

variable {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}

private theorem sg {p} {b} (h : r.Most p b) :
    ∃ f, (∀ x, f x ∈ Icc (0:ℝ) b) ∧ ∀ l, (if p l then 0 else 1) ≤ r.slope f l := by
  obtain ⟨f,hf,k⟩ := h
  have m : Monotone f := by
    intro x y h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    let l : Layer A := ⟨x,y,h⟩
    have t : 0 ≤ r.slope f l := le_trans (by dsimp only; split <;> norm_num) (hf l)
    exact sub_nonneg.mp ((r.width_slope f l) ▸ mul_nonneg (r.width_pos l).le t)
  refine ⟨fun x => f x - f ⊥,fun x => ⟨sub_nonneg.mpr (m bot_le),
    (sub_le_sub_right (m le_top) _).trans k⟩,fun l => ?_⟩
  simpa [slope] using hf l


theorem Most.all {ι : Type*} {p : ι → Layer A → Prop} {b : ι → ℝ} {c : ℝ}
    (h : ∀ i, r.Most (p i) (b i)) (hb : ∀ s : Finset ι, ∑ i ∈ s, b i ≤ c) :
    r.Most (fun l => ∀ i, p i l) c := by
  choose f hf g using fun i => sg (h i)
  have fn x i := (hf i x).1
  have fb x s : ∑ i ∈ s, f i x ≤ c :=
    (Finset.sum_le_sum fun i _ => (hf i x).2).trans (hb s)
  have hs x := (summable_of_sum_le (fn x) (fb x)).hasSum
  refine ⟨fun x => ∑' i, f i x, fun l => ?_, (sub_le_self _
    (tsum_nonneg (fn _))).trans (le_of_tendsto (hs ⊤) (.of_forall (fb ⊤)))⟩
  have hn i : 0 ≤ r.slope (f i) l := le_trans (by split <;> norm_num) (g i l)
  have lim : HasSum (fun i => r.slope (f i) l) (r.slope (fun x => ∑' i, f i x) l) :=
    ((hs _).sub (hs _)).div_const _
  rw [← lim.tsum_eq]
  dsimp only
  split
  · exact tsum_nonneg hn
  · rename_i h'
    obtain ⟨i,hi⟩ := not_forall.mp h'
    exact (by simpa [hi] using g i l : 1 ≤ r.slope (f i) l).trans
      (lim.summable.le_tsum i (fun j _ => hn j))

end Ruler

namespace Sector.Paint

open Probability.Langlands

variable {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}


variable {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  (w : Paint r X)

private theorem regular {s : Set X} (hs : MeasurableSet s) :
    ∀ᶠ c in r.choices, ∃ L ∈ c.layers,
      ∀ ε : ℝ, 0 < ε → ∃ K ⊆ s, IsCompact K ∧ ∀ l ∈ L, (w.law l).real (s \ K) < ε := by
  rw [Ruler.eventually_iff]
  intro b hb
  let D := {q : ℚ // (0:ℝ) < q}
  obtain ⟨d,p,h⟩ := (countable_univ (α := D)).exists_pos_forall_sum_le hb
  have one (q : D) : ∃ K ⊆ s, IsCompact K ∧
      r.Most (fun l => (w.law l).real (s \ K) < q.val) (d q) := by
    have e := mul_pos q.property (p q)
    obtain ⟨K,hk,g,t⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top (w.mass ⊤) _)
      (ENNReal.ofReal_pos.mpr e).ne'
    refine ⟨K,hk,g,(w.budget (hs.diff g.measurableSet)).most q.property
      (fun _ => measureReal_nonneg) (fun _ h => h) ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top t.le).trans_eq (ENNReal.toReal_ofReal e.le)
  choose K hk g t using one
  refine (Ruler.Most.all t (fun f => h f (subset_univ _))).typical.mono ?_ le_rfl
  intro c hc
  refine ⟨_,hc,fun ε hp => ?_⟩
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn hp

  exact ⟨_,hk ⟨q,hq⟩,g _,fun _ hl => (hl ⟨q,hq⟩).trans lt⟩

theorem tight :
    ∀ᶠ c in r.choices, ∃ S, IsTightMeasureSet S ∧ ∀ᶠ l in c.layers, w.law l ∈ S := by
  filter_upwards [w.regular .univ] with c hc
  obtain ⟨L,hL,h⟩ := hc
  refine ⟨w.law '' L, ?_, mem_of_superset hL (fun _ hl => ⟨_,hl,rfl⟩)⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hp
  obtain ⟨t,_,tp,te⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp
  obtain ⟨K,_,hk,g⟩ := h t (ENNReal.ofReal_pos.mp tp)
  refine ⟨K,hk,?_⟩
  rintro _ ⟨l,hl,rfl⟩
  simpa [sdiff_eq] using (ENNReal.ofReal_le_ofReal (g l hl).le).trans te.le

private theorem upper {s : Set X} (hs : MeasurableSet s) :
    ∀ᶠ c in r.choices, ∀ ν, LawLimit w.law c.layers ν →
      ∀ b, ν.real s < b → ∀ᶠ l in c.layers, (w.law l).real s < b := by
  filter_upwards [w.regular hs] with c hc ν lim b hb
  have := lim.prob
  obtain ⟨L,hL,h⟩ := hc
  obtain ⟨d,a,z⟩ := exists_between hb
  obtain ⟨K,hk,g,t⟩ := h (b-d) (sub_pos.mpr z)

  have bd : 1 - d < ν.real Kᶜ := by
    simpa [measureReal_compl g.measurableSet] using
      (measureReal_mono (μ := ν) hk).trans_lt a
  filter_upwards [open_lower lim g.isClosed.isOpen_compl bd,hL] with l lo hi
  have diff := t l hi
  rw [measureReal_sdiff hk g.measurableSet] at diff
  rw [measureReal_compl g.measurableSet,probReal_univ] at lo
  linarith

theorem event {s : Set X} (hs : MeasurableSet s) :
    ∀ᶠ c in r.choices, ∀ ν, LawLimit w.law c.layers ν →
      Tendsto (fun l => (w.law l).real s) c.layers (𝓝 (ν.real s)) := by
  filter_upwards [w.upper hs,w.upper hs.compl] with c h g ν lim
  have := lim.prob
  refine tendsto_order.2 ⟨fun b hb => ?_, h ν lim⟩
  simpa [measureReal_compl hs] using g ν lim (1-b) (by simpa [measureReal_compl hs])


omit [PolishSpace X] in
theorem moment {f : X → ℝ} (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (hf : Integrable f (w.mass ⊤)) :
    ∀ᶠ c in r.choices, ∀ ν, LawLimit w.law c.layers ν → Integrable f ν := by
  rw [Ruler.eventually_iff]
  intro b hb
  obtain ⟨C,hC⟩ := exists_gt (max 0 ((∫ x, f x ∂w.mass ⊤) / b))
  have h : r.Most (fun l => ∫ x, f x ∂w.law l < C) b :=
    (w.budget_integral hf).most (max_lt_iff.mp hC).1 (fun _ => integral_nonneg nn)
      (fun _ t => t) ((div_lt_iff₀ hb).mp (max_lt_iff.mp hC).2).le
  refine h.typical.mono ?_ le_rfl
  intro c he ν lim
  have := lim.prob
  let g (n : ℕ) := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (f x) n)
    (cf.min continuous_const) n (fun x => by
      rw [Real.norm_of_nonneg (le_min (nn x) (by positivity))]
      exact min_le_right ..)
  let u n x := ENNReal.ofReal (g n x)
  have eq (x) : ENNReal.ofReal (f x) = ⨆ n, u n x := by
    obtain ⟨n,hn⟩ := exists_nat_gt (f x)
    exact le_antisymm (le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le)))
      (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left ..))
  refine ⟨cf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall nn)).mpr ?_⟩

  simp_rw [eq]
  rw [lintegral_iSup (f := u) (fun n => (g n).continuous.measurable.ennreal_ofReal)
    (fun _ _ h x => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast h)))]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
  dsimp only [u]
  rw [← ofReal_integral_eq_lintegral_ofReal ((g n).integrable ν)
    (.of_forall fun x => le_min (nn x) (by positivity))]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto (lim.integral (g n)) ?_)
  filter_upwards [he] with l hl
  exact (integral_mono ((g n).integrable _) (w.integrable l hf)
    (fun _ => min_le_left ..)).trans hl.le

end Sector.Paint
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
