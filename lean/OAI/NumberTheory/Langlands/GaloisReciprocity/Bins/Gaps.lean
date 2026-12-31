module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedScoreGrid
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Opening gaps at bin edges

Auxiliary to the tangent-pair theorem (Paper 8).
Move a score slightly to create gaps, estimating cost by boundary mass.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bins

open MeasureTheory Set Filter
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

public theorem band_cost (μ : Measure ℝ) [SFinite μ] (w : ℝ) :
    Measurable (fun x => μ (Ico x (x + w))) ∧
    ∫⁻ x, μ (Ico x (x + w)) = ENNReal.ofReal w * μ univ := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun x => (Ico x (x + w)).indicator 1
  have hf : Measurable (Function.uncurry f) := by
    let d : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.2 < p.1 + w}
    have hd : MeasurableSet d :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.add_const _))
    convert (measurable_const (a := (1 : ℝ≥0∞))).indicator hd using 1
    ext q
    simp only [Function.uncurry, f, d, indicator, mem_Ico, mem_ofPred_eq, Pi.one_apply]
  have hi x : μ (Ico x (x + w)) = ∫⁻ y, f x y ∂μ := (lintegral_indicator_one measurableSet_Ico).symm
  simp_rw [hi]
  refine ⟨hf.lintegral_prod_right, ?_⟩
  rw [lintegral_lintegral_swap hf.aemeasurable, ← lintegral_const]
  refine lintegral_congr fun y => ?_
  have he x : f x y = (Ioc (y - w) y).indicator 1 x := by
    simp only [f, indicator, mem_Ico, mem_Ioc, sub_lt_iff_lt_add, and_comm, Pi.one_apply]
  rw [lintegral_congr he, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc,
    sub_sub_cancel]

variable (b : Bins)

def push (w x : ℝ) : ℝ :=
  max x (Finset.univ.sup' Finset.univ_nonempty fun i =>
    if b.edge i ≤ x then b.edge i + w else x)

variable {w x y : ℝ}

theorem le_push : x ≤ b.push w x := le_max_left ..

theorem edge_le_push (i : Fin (b.n + 1)) (h : b.edge i ≤ x) :
    b.edge i + w ≤ b.push w x := by
  apply le_trans _ (le_max_right ..)
  simpa only [ite_eq_left h] using Finset.le_sup'
    (fun j => if b.edge j ≤ x then b.edge j + w else x) (Finset.mem_univ i)

theorem push_case (w x : ℝ) : b.push w x = x ∨
    ∃ i, x ∈ Ico (b.edge i) (b.edge i + w) ∧ b.push w x = b.edge i + w := by
  unfold push
  generalize hf : (fun i => if b.edge i ≤ x then b.edge i + w else x) = f
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [hi, ← hf]
  dsimp only
  split
  next he =>
    rcases le_or_gt (b.edge i + w) x with h | h
    · exact .inl (max_eq_left h)
    · exact .inr ⟨i, ⟨he, h⟩, max_eq_right h.le⟩
  · exact .inl (max_self _)

theorem monotone_push : Monotone (b.push w) := by
  intro x y h
  rcases b.push_case w x with e | ⟨i, h', e⟩
  · exact e.trans_le (h.trans b.le_push)
  · exact e.trans_le (b.edge_le_push i (h'.1.trans h))

theorem push_lt (h : w < b.mesh) (j : Fin (b.n + 1)) (hx : x < b.edge j) :
    b.push w x < b.edge j := by
  rcases b.push_case w x with e | ⟨i, h', e⟩
  · exact e.trans_lt hx
  rw [e]
  have hji : j < i := lt_of_not_ge fun le =>
    (h'.1.trans_lt hx).not_ge (b.strictAnti.antitone le)
  exact (add_lt_add_right h _).trans_le (b.sep hji)

theorem push_diff_sq_le : (b.push w x - x)^2 ≤ w^2 := by
  rcases b.push_case w x with e | ⟨i, h, e⟩
  · rw [e, sub_self, zero_pow (by decide)]; exact sq_nonneg _
  apply pow_le_pow_left₀ (sub_nonneg.mpr b.le_push)
  linarith [h.1]

theorem integral_push (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫ x, (b.push w x - x)^2 ∂μ ≤
      w^2 * (∑ i, μ (Ico (b.edge i) (b.edge i + w))).toReal := by
  let d i := Ico (b.edge i) (b.edge i + w)
  let s := ⋃ i, d i
  have hs : MeasurableSet s := MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hle (x : ℝ) : (b.push w x - x)^2 ≤ s.indicator (fun _ => w^2) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact b.push_diff_sq_le
    rcases b.push_case w x with e | ⟨i, h, e⟩
    · simp [e, indicator_of_notMem hx]
    · exact (hx (mem_iUnion.mpr ⟨i, h⟩)).elim
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator hs) (.of_forall hle)).trans ?_
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm (μ.real s)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _)
  simpa [s, d] using measure_biUnion_finset_le (μ := μ) Finset.univ d

/-- Open a gap of width `w` above each edge, paying d₂ at most width times square-root
of total boundary mass. -/
public theorem exists_gaps (Y : Score2 L) (hw : 0 ≤ w) (h : w < b.mesh) :
    ∃ Z : Score2 L,
      dist Z Y ≤ w * Real.sqrt (∑ i, Y.law (Ico (b.edge i) (b.edge i + w))).toReal ∧
      ∀ i t, t ∈ Icc (b.edge i) (b.edge i + w) → Z.ge t = Y.ge (b.edge i) := by
  let Z₀ := Y.map (b.push w) b.monotone_push
  have zr : Y.grid.Realizes Z₀ (b.push w) :=
    Y.realizes.map (b.push w) b.monotone_push
  have yi : Integrable (fun x => x^2) Y.grid.law := Y.realizes.l2_iff.mp Y.l2
  have zi : Z₀.L2 := by
    rw [zr.l2_iff]
    refine ((yi.add (integrable_const (w^2))).const_mul 2).mono_nonneg
      (zr.meas.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
      (.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    nlinarith [b.push_diff_sq_le (w := w) (x := x), sq_nonneg (b.push w x - 2*x)]
  refine ⟨⟨Z₀, zi⟩, ?_, ?_⟩
  · rw [Score2.dist_eq, zr.d2 Y.realizes, Y.law_grid]
    refine (Real.sqrt_le_sqrt (b.integral_push Y.law)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw]
  · intro i t ht
    change Z₀.ge t = _
    rw [← zr.cut_ge, ← Y.realizes.cut_ge]
    congr 1
    ext x
    exact ⟨fun hx => le_of_not_gt fun hx' => (b.push_lt h i hx').not_ge (ht.1.trans hx),
      fun hx => ht.2.trans (b.edge_le_push i hx)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bins
