module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Plays
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Blend
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Tape
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Calm

/-! Stationarizing sequence laws. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open MeasureTheory.Langlands
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {e : Amp} {l : Label K C} {J : Links C} {m : ProbabilityMeasure (Tape e K)}

def scroll (i : ℤ) (t : Tape e K) := shift i t.2

@[fun_prop] lemma continuous_shift (i : ℤ) : Continuous (shift (K := K) i) := by
  unfold shift; fun_prop

@[fun_prop] lemma continuous_scroll (i : ℤ) : Continuous (scroll (K := K) (e := e) i) :=
  (continuous_shift i).comp continuous_snd

lemma range_weights (N : ℕ+) : Weighs (Finset.range N) (fun _ => (N.val : ℝ)⁻¹) := by
  have hp : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.pos
  exact ⟨fun _ _ => (inv_pos.mpr hp).le, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']⟩

/-- Average of N consecutive shifts. -/
def reel (m : ProbabilityMeasure (Tape e K)) (N : ℕ+) : ProbabilityMeasure (ℤ → K) :=
  ⟨blend (Finset.range N) (fun _ => (N.val : ℝ)⁻¹)
      (fun i => m.toMeasure.map (scroll i)),
    (range_weights N).prob fun _ _ =>
      (Measure.isProbabilityMeasure_map_iff (continuous_scroll _).measurable.aemeasurable).mpr inferInstance⟩

lemma reel_integral {f : (ℤ → K) → ℝ}
    (hf : ∀ μ : Measure (ℤ → K), [IsFiniteMeasure μ] → Integrable f μ) (N : ℕ+) :
    ∫ x, f x ∂(reel m N).toMeasure = (N.val : ℝ)⁻¹ *
      ∑ i ∈ Finset.range N, ∫ t, f (scroll i t) ∂m.toMeasure := by
  refine ((range_weights N).integral (fun _ _ => hf _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (continuous_scroll _).measurable.aemeasurable (hf _).aestronglyMeasurable]

lemma reel_marginal (h : Spans l J Set.univ m) (N : ℕ+) (k : ℤ) :
    (reel m N).toMeasure.map (fun x => x k) = haarProb K := by
  apply (range_weights N).map (measurable_pi_apply _)
  intro i _
  rw [Measure.map_map (measurable_pi_apply _) (continuous_scroll i).measurable]
  exact h.label (Set.mem_univ ((i : ℤ) + k))

lemma reel_bound (N : ℕ+) {f : (ℤ → K) → ℝ}
    (hf : Continuous f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ x, f (shift 1 x) ∂(reel m N).toMeasure) -
     (∫ x, f x ∂(reel m N).toMeasure)‖ ≤ (N.val : ℝ)⁻¹ * (M + M) := by
  rw [reel_integral (f := fun x => f (shift 1 x))
      (fun μ _ => (BM.of_cont (hf.comp (continuous_shift 1))).integrable μ),
    reel_integral (fun μ _ => (BM.of_cont hf).integrable μ),
    ← mul_sub, ← Finset.sum_sub_distrib]
  let a := fun i : ℕ => ∫ t, f (scroll i t) ∂m.toMeasure
  have eq (i : ℕ) (t : Tape e K) : shift 1 (scroll i t) = scroll (↑(i+1 : ℕ)) t := by
    ext; simp [scroll, shift, add_assoc]
  simp_rw [eq]
  change ‖_ * (∑ i ∈ Finset.range N, (a (i+1) - a i))‖ ≤ _
  have hp : 0 ≤ (N.val : ℝ)⁻¹ := by positivity
  rw [Finset.sum_range_sub, norm_mul, Real.norm_of_nonneg hp]
  have bd (i) : ‖a i‖ ≤ M :=
    (norm_integral_le_of_norm_le_const (.of_forall fun _ => hb _)).trans (by simp)
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (bd _) (bd _))) hp

lemma invariant_of_one {μ : Measure (ℤ → K)} (h : μ.map (shift 1) = μ)
    (i : ℤ) : μ.map (shift i) = μ := by
  have add (k) : μ.map (shift (k+1)) = μ.map (shift k) := by
    have : shift (K := K) (k+1) = shift k ∘ shift 1 := by
      ext; simp [shift, ← add_assoc, add_comm k 1]
    rw [this, ← Measure.map_map (continuous_shift _).measurable (continuous_shift _).measurable, h]
  induction i using Int.induction_on with
  | zero => rw [show shift (K := K) 0 = id by ext; simp [shift], Measure.map_id]
  | succ i ih => rw [add, ih]
  | pred i ih => rw [← add, sub_add_cancel, ih]

lemma plays_reel (h : Spans l J Set.univ m) {N : ℕ → ℕ+}
    (hn : Tendsto (fun n => ((N n).val : ℝ)) atTop atTop)
    {p : ProbabilityMeasure (ℤ → K)} (hp : Tendsto (fun n => reel m (N n)) atTop (𝓝 p)) :
    Plays l J p where
  marginal i := weak_map hp (continuous_apply i) (.of_forall fun _ => reel_marginal h _ i)
  links i j := by
    let s := (fun x : ℤ → K => (l.mark (x i), l.mark (x (i+j)))) ⁻¹' J.edge j
    have c : IsClosed s := (J.closed j).preimage (by fun_prop)
    refine weak_closed hp (s := s) c (.of_forall fun n => ?_)
    dsimp only [reel, ProbabilityMeasure.toMeasure]
    apply blend_ae
    intro k _ _
    apply (ae_map_iff (continuous_scroll k).measurable.aemeasurable c.measurableSet).mpr
    simpa only [s, Set.mem_preimage, scroll, shift, ← add_assoc] using!
      h.links (k+i) (Set.mem_univ _) j (Set.mem_univ _)
  invariant := by
    apply invariant_of_one
    let := TopologicalSpace.metrizableSpaceMetric (ℤ → K)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (continuous_shift 1).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    refine sub_eq_zero.mp (tendsto_nhds_unique
      ((weak_test hp (f.continuous.comp (continuous_shift 1))).sub (weak_test hp f.continuous))
      (squeeze_zero_norm (fun n => reel_bound (N n) f.continuous f.norm_coe_le_norm) ?_))
    simpa using (tendsto_inv_atTop_zero.comp hn).mul_const (‖f‖ + ‖f‖)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
