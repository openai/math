module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Traces by integration

Like `../../FieldSetup/Scope/Quorum`, but we need neither Borel nor even null boundary.
We can enlarge the plaque algebra as long as the masses agree with a
label probability.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
open MeasureTheory Set MulOpposite

variable {R : Roster} {D : Setting R}
variable [MeasurableSpace D.D] (μ : Measure D.D) [IsProbabilityMeasure μ]

@[expose] public def ByIntegral (v : D.Trace) : Prop :=
  ∀ f, v f = ∫ d, f (D.plaques.diagram d) ∂μ

variable (mass : ∀ s, D.plaques.μ s = μ.real s)
include mass

private lemma measurable {s} (hs : s ∈ D.plaques.large) :
    NullMeasurableSet s μ := by
  have plus : μ.real s + μ.real sᶜ = μ.real univ := by
    rw [← mass, ← mass, ← mass, ← D.plaques.add hs (D.plaques.alg.compl_mem hs)
      disjoint_compl_right, union_compl_self]
  let t := toMeasurable μ s
  have m : MeasurableSet t := measurableSet_toMeasurable ..
  have mass' : μ.real t = μ.real s := congrArg ENNReal.toReal (measure_toMeasurable ..)
  have le : μ.real sᶜ ≤ μ.real tᶜ := by
    rw [measureReal_compl m, ← plus, mass', add_sub_cancel_left]
  have le' : μ sᶜ ≤ μ tᶜ :=
    (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp le
  have n := m.compl.nullMeasurableSet (μ := μ)
  exact .of_compl (n.congr (ae_eq_of_subset_of_measure_ge
    (compl_subset_compl.mpr (subset_toMeasurable ..)) le' n (measure_ne_top μ _)))

local notation "diag" => D.plaques.diagram

public lemma integrable_diagram (f : LocallyConstant D.Stone ℝ) :
    Integrable (fun d => f (diag d)) μ := by
  have hf : NullMeasurable (fun d => f (diag d)) μ :=
    fun s _ => measurable μ mass (D.plaques.diagram_preimage_mem
      (show IsClopen (f ⁻¹' s) from
        ⟨isOpen_compl_iff.mp (f.isLocallyConstant sᶜ), f.isLocallyConstant s⟩))
  obtain ⟨C, hC⟩ := (isCompact_range f.continuous.norm).bddAbove
  exact .of_bound hf.aemeasurable.aestronglyMeasurable C
    (.of_forall fun d => hC (mem_range_self _))

public lemma byIntegral_exists : ∃ v : D.Trace, ByIntegral μ v := by
  have int := integrable_diagram μ mass
  let v : D.Trace :=
    { toFun := fun f => ∫ d, f (diag d) ∂μ
      map_add' f g := integral_add (int f) (int g)
      map_smul' c f := integral_smul c _ }
  exact ⟨v, fun _ => rfl⟩

variable {μ} {v : D.Trace}

public lemma ByIntegral.average (inv : ∀ j : R.JAll, MeasurePreserving (op j • ·) μ μ)
    (vf : ByIntegral μ v) : D.Average v := by
  refine { nonneg := ?_, invariant := ?_, total := ?_ }
  · intro f h
    rw [vf]
    exact integral_nonneg fun d => h _
  · intro f g j h
    have eq (d : D.D) : f (diag d) = g (diag (op j • d)) := by
      rw [h, D.plaques.diagram_smul]
    rw [vf, vf]
    simp_rw [eq]
    rw [← integral_map (f := fun d => g (diag d)) (inv j).measurable.aemeasurable, (inv j).map_eq]
    rw [(inv j).map_eq]
    exact (integrable_diagram μ mass g).aestronglyMeasurable
  · rw [vf]
    change (∫ _ : D.D, (1 : ℝ) ∂μ) = 1
    simp

public lemma ByIntegral.amount (vf : ByIntegral μ v) {s} (hs : s ∈ D.plaques.large)
    (f : LocallyConstant D.Stone ℝ)
    (hf : ∀ d, f (diag d) = s.indicator (fun _ => 1) d) :
    v f = D.plaques.μ s := by
  rw [vf]
  simp_rw [hf]
  rw [integral_indicator₀ (measurable μ mass hs), setIntegral_const, smul_eq_mul, mul_one, mass]

public lemma ByIntegral.weight (vf : ByIntegral μ v) (r) :
    D.weight v r = D.plaques.μ r.S / R.Haar.real r.K := by
  rw [weight_eq]
  congr 1
  apply vf.amount mass r.large
  intro d
  rw [LocallyConstant.coe_charFn, ← Set.indicator_comp_right,
    D.plaques.diagram_preimage_extend r.large]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
