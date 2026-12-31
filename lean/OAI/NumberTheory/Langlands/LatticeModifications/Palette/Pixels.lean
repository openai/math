module

public import OAI.MeasureTheory.Langlands.ConvolutionOrZero

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Product accounting for mesh success events

Alongside unmarked (residual) blocks, we accumulate blocks marked each
by one grade coordinate. This is done by convolution of measures on
`ℝ × (ι → ℝ)` (adding scores and marks; the latter on disjoint supports).
Here we relate this procedure to the product measure, with an eye toward
`Backend.Estimate`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open MeasureTheory.Langlands

open _root_.MeasureTheory ProbabilityTheory

variable {ι : Type*}

open Classical in
def dash (i : ι) (x : ℝ) (j : ι) : ℝ :=
  if i = j then x else 0

def mark (i : ι) (p : ℝ × ℝ) : ℝ × (ι → ℝ) :=
  (p.1, dash i p.2)

theorem measurable_dash (i : ι) : Measurable (dash i) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : i = j <;> simp [dash, h]
  exact measurable_id

theorem measurable_mark (i : ι) : Measurable (mark i) :=
  measurable_fst.prodMk ((measurable_dash i).comp measurable_snd)

variable [Fintype ι]

def traces (S : Finset ι) : (ι → ℝ × ℝ) → ℝ × (ι → ℝ) :=
  ∑ i ∈ S, fun p => mark i (p i)

theorem traces_univ (p : ι → ℝ × ℝ) :
    traces Finset.univ p = (∑ i, (p i).1, fun i => (p i).2) := by
  classical
  ext <;> simp [traces, mark, dash, Prod.fst_sum, Prod.snd_sum]

theorem measurable_traces (S : Finset ι) : Measurable (traces S) := by
  rw [show traces S = fun p => ∑ i ∈ S, mark i (p i) by funext p; simp [traces]]
  exact Finset.measurable_sum S (fun i _ => (measurable_mark i).comp (measurable_pi_apply i))


variable (μ : ι → Measure (ℝ × ℝ))

def pixels (S : Finset ι) : Measure (ℝ × (ι → ℝ)) :=
  (Measure.pi μ).map (traces S)

/-- Residual block and a set of marked blocks. -/
def canvas (v : ℝ) (S : Finset ι) : Measure (ℝ × (ι → ℝ)) :=
  convOrZero ((gaussianReal 0 v.toNNReal).map fun x => (x, 0)) (pixels μ S)

variable [∀ i, IsProbabilityMeasure (μ i)]

instance (S : Finset ι) : IsFiniteMeasure (pixels μ S) := by unfold pixels; infer_instance

theorem canvas_eq_conv (v : ℝ) (S : Finset ι) :
    canvas μ v S = ((gaussianReal 0 v.toNNReal).map fun x ↦ (x, 0)) ∗ pixels μ S :=
  convOrZero_eq_conv _

theorem pixels_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S) :
    pixels μ (insert i S) = (μ i).map (mark i) ∗ pixels μ S := by
  let f (j : ι) (v : ι → ℝ × ℝ) := mark j (v j)
  have hiid : iIndepFun f (Measure.pi μ) :=
    iIndepFun_pi fun j => (measurable_mark j).aemeasurable
  have hm j : Measurable (f j) := (measurable_mark j).comp (measurable_pi_apply j)
  have he := (hiid.indepFun_finsetSum_of_notMem hm hi).symm.map_add_eq_map_conv_map
    (hm i) (measurable_traces _)
  rw [pixels, traces, Finset.sum_insert hi, ← (measurePreserving_eval μ i).map_eq,
    Measure.map_map (measurable_mark _) (measurePreserving_eval μ i).measurable]
  exact he

theorem canvas_insert (v : ℝ) [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S) :
    canvas μ v (insert i S) = (μ i).map (mark i) ∗ canvas μ v S := by
  rw [canvas_eq_conv, canvas_eq_conv, pixels_insert μ hi, ← Measure.conv_assoc, ← Measure.conv_assoc]
  rw [Measure.conv_comm _ ((μ i).map (mark i))]

theorem canvas_empty (v : ℝ) :
    canvas μ v ∅ = (gaussianReal 0 v.toNNReal).map (fun x => (x, 0)) := by
  have : pixels μ ∅ = Measure.dirac 0 := by
    rw [pixels, show traces (ι := ι) ∅ = fun _ => 0 by simp [traces]; rfl]
    simp
  rw [canvas_eq_conv, this, Measure.conv_dirac_zero]

theorem canvas_univ (v : ℝ) :
    canvas μ v Finset.univ =
      ((gaussianReal 0 v.toNNReal).prod (Measure.pi μ)).map
        (fun p => (p.1 + ∑ i, (p.2 i).1, fun i => (p.2 i).2)) := by
  rw [canvas_eq_conv, Measure.conv, pixels,
    Measure.map_prod_map _ _ (by fun_prop) (measurable_traces _),
    Measure.map_map measurable_add (Measurable.prodMap (by fun_prop) (measurable_traces _))]
  simp [Function.comp_def, traces_univ, Prod.add_def]

theorem canvas_prepend {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (S : Finset ι) :
    canvas μ (v + w) S =
      ((gaussianReal 0 v.toNNReal).map fun x => (x, 0)) ∗ canvas μ w S := by
  rw [canvas_eq_conv, canvas_eq_conv, ← Measure.conv_assoc]
  congr 1
  rw [Real.toNNReal_add hv hw,
    show gaussianReal 0 (v.toNNReal + w.toNNReal) =
        gaussianReal 0 v.toNNReal ∗ gaussianReal 0 w.toNNReal by
      rw [gaussianReal_conv_gaussianReal, add_zero]]
  have hm : Measurable (fun x : ℝ => (x, (0 : ι → ℝ))) := by fun_prop
  rw [Measure.conv, Measure.conv, Measure.map_prod_map _ _ hm hm, Measure.map_map hm measurable_add,
    Measure.map_map measurable_add (hm.prodMap hm)]
  simp [Function.comp_def, Prod.add_def]

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
