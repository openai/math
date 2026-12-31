module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Fare
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.BM
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Graph

/-! Kernel calculus. -/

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
  {e : Amp}
  {d : ℝ} {U V : Profile K}

def radius (U : Profile K) : ℝ :=
  Classical.choose (IsCompact.exists_bound_of_continuousOn
    (f := fun z => z.1.toAdd) U.hasCompactSupport (by fun_prop))

lemma bound_radius {x : ℝ} {a : K} (h : U (ofAdd x,a) ≠ 0) :
    |x| ≤ radius U :=
  Classical.choose_spec (IsCompact.exists_bound_of_continuousOn
    (f := fun z => z.1.toAdd) U.hasCompactSupport (by fun_prop))
    _ (subset_tsupport _ h)

lemma bound_chord {p : K × K} {x : ℝ} (h : chord d U V p x ≠ 0) :
    |x| ≤ radius U ∧ |x+d| ≤ radius V :=
  ⟨bound_radius (left_ne_zero_of_mul h), bound_radius (right_ne_zero_of_mul h)⟩

lemma chord_BM : BM (Function.uncurry (chord d U V)) :=
  ((BM.profile U).comp (p := fun y : (K × K) × ℝ => (ofAdd y.2, y.1.1)) (by fun_prop)).mul
    ((BM.profile V).comp (p := fun y : (K × K) × ℝ => (ofAdd (y.2+d), y.1.2)) (by fun_prop))

lemma chord_dominator (d) (U V : Profile K) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ p x, ‖chord d U V p x‖ ≤ b x := by
  obtain ⟨M,hM⟩ := (chord_BM (d := d) (U := U) (V := V)).bdd
  refine ⟨(Set.Icc (-radius U) (radius U)).indicator (fun _ => M),
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)), fun p x => ?_⟩
  rw [Set.indicator_apply]
  split
  · exact hM (p,x)
  · rename_i hx
    have : chord d U V p x = 0 := by
      by_contra h
      exact hx (abs_le.mp (bound_chord h).1)
    simp [this]

variable {X : Type} [MeasurableSpace X] {f : X → K × K}

lemma chord_integrable (hf : Measurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun y => chord d U V (f y.1) y.2) (μ.prod volume) := by
  obtain ⟨b,ib,hb⟩ := chord_dominator d U V
  exact (ib.comp_snd μ).mono' (chord_BM.meas.comp
    (Measurable.prodMk (hf.comp measurable_fst) measurable_snd)).aestronglyMeasurable
    (.of_forall fun _ => hb ..)

lemma tone_integrable (hf : Measurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun y => tone d U V (f y)) μ :=
  (chord_integrable hf μ).integral_prod_left

@[fun_prop] lemma pairMap_cont (j) : Continuous (pairMap j : (ℤ → K) → _) := by
  unfold pairMap
  fun_prop

lemma echo_eq (j) (m : ProbabilityMeasure (ℤ → K)) :
    echo e j m U V = coef e j *
      ∫ x, ∫ l, chord (step e j) U V (pairMap j l) x ∂m.toMeasure :=
  congrArg _ (integral_integral_swap (chord_integrable (pairMap_cont j).measurable m.toMeasure))

variable {m : ProbabilityMeasure (ℤ → K)} {u : ℕ → ProbabilityMeasure (ℤ → K)}
  (hu : Tendsto u atTop (𝓝 m))
  (marg : ∀ n i, (u n).toMeasure.map (fun x => x i) = haarProb K)
include hu marg

lemma echo_limit (j) :
    Tendsto (fun n => echo e j (u n) U V) atTop (𝓝 (echo e j m U V)) := by
  simp only [echo_eq]
  apply Tendsto.const_mul
  obtain ⟨b,ib,hb⟩ := chord_dominator (step e j) U V
  refine tendsto_integral_of_dominated_convergence b (fun n =>
    (chord_integrable (pairMap_cont j).measurable _).integral_prod_right.aestronglyMeasurable)
    ib ?_ (.of_forall fun x => ?_)
  · intro n
    refine .of_forall fun x => ?_
    apply le_trans (norm_integral_le_of_norm_le_const (.of_forall fun l => hb (pairMap j l) x))
    simp
  · simpa only [one_mul] using! weak_pair hu
      (continuous_apply 0) (.of_forall fun n => marg n 0)
      (continuous_apply (j : ℤ)) (.of_forall fun n => marg n j)
      ((BM.profile U).comp (p := fun a => (ofAdd x,a)) (by fun_prop))
      ((BM.profile V).comp (p := fun a => (ofAdd (x+step e j),a)) (by fun_prop))
      (continuous_const (y := (1 : ℝ)))

lemma fare_limit (J) :
    Tendsto (fun n => fare e J (u n) U V) atTop (𝓝 (fare e J m U V)) :=
  tendsto_finsetSum J fun j _ => (echo_limit hu marg j).add (echo_limit hu marg j)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
