module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DifferentialSpan
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ImplicitFunctions

/-! # Adjoining comparison values over a parameter field -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set IntermediateField Fields KaehlerDifferential

/-- Samples of chart outputs at points defined over `F`. -/
def samples (S : Set Chart) (F : CF) : Set ℂ :=
  ⋃ c ∈ S, ⋃ x ∈ c.dom, ⋃ (_ : range x ⊆ (F : Set ℂ)), c.outputs x

/-- Grow a field by evaluations and algebraic closure. -/
def evaluationField (S : Set Chart) (F : CF) : CF :=
  (F.adjoinSet (samples S F)).acl

variable {S T : Set Chart} {F K : CF} {z : ℂ}

/-! ### Field bookkeeping -/

theorem acl_le_algClosed [IsAlgClosed K] : F.acl ≤ K ↔ F ≤ K :=
  ⟨le_trans F.le_acl, fun h => (acl_mono h).trans_eq (acl_eq_self _)⟩

theorem qbar_le_algClosed (F : CF) [IsAlgClosed F] : qbar ≤ F := by
  rw [qbar, ← acl_bot, acl_le_algClosed]
  exact bot_le

theorem zeroSpan_bot : dSpan ℚ ((⊥ : CF) : Set ℂ) = ⊥ := by
  rw [← adjoin_empty, dSpan_adjoin, dSpan_empty]

theorem zeroSpan_qbar : dSpan ℚ (qbar : Set ℂ) = ⊥ := by
  rw [qbar, ← acl_bot, dSpan_acl, zeroSpan_bot]

theorem mem_samples :
    z ∈ samples S F ↔
      ∃ c ∈ S, ∃ x ∈ c.dom, range x ⊆ (F : Set ℂ) ∧ z ∈ c.outputs x := by
  simp only [samples, mem_iUnion, exists_prop]

theorem samples_subset {Z : Set ℂ} :
    samples S F ⊆ Z ↔
      ∀ c ∈ S, ∀ x ∈ c.dom, range x ⊆ (F : Set ℂ) → c.outputs x ⊆ Z := by
  simp only [samples, iUnion_subset_iff]

theorem Chart.outputs_subset_samples {c : Chart} (hc : c ∈ S)
    {x} (hx : x ∈ c.dom) (h : range x ⊆ (F : Set ℂ)) :
    c.outputs x ⊆ samples S F :=
  samples_subset.mp Subset.rfl c hc x hx h

theorem Panel.outputs_subset_samples {P : Panel} (hP : P.In S)
    {x} (hx : x ∈ P.dom) (h : P.inputs x ⊆ (F : Set ℂ)) :
    P.outputs x ⊆ samples S F :=
  iUnion_subset fun i => Chart.outputs_subset_samples (hP i) (hx i)
    (range_subset_iff.mpr fun b => h (P.mem_inputs x i b))

theorem samples_mono (h : S ⊆ T) (hf : F ≤ K) : samples S F ⊆ samples T K :=
  samples_subset.mpr fun _ hc _ hx h' =>
    Chart.outputs_subset_samples (h hc) hx (h'.trans hf)

instance (S : Set Chart) (F : CF) : IsAlgClosed (evaluationField S F) := by
  unfold evaluationField
  infer_instance

theorem evaluationField_le [IsAlgClosed K] :
    evaluationField S F ≤ K ↔ F ≤ K ∧ samples S F ⊆ (K : Set ℂ) := by
  rw [evaluationField, acl_le_algClosed, adjoinSet_le_iff]

theorem le_evaluationField (S : Set Chart) (F : CF) : F ≤ evaluationField S F :=
  (evaluationField_le.mp le_rfl).1

theorem samples_subset_evaluationField : samples S F ⊆ (evaluationField S F : Set ℂ) :=
  (evaluationField_le.mp le_rfl).2

theorem evaluationField_mono (h : S ⊆ T) (hf : F ≤ K) : evaluationField S F ≤ evaluationField T K :=
  acl_mono (adjoinSet_mono hf (samples_mono h hf))

theorem chartDiscrepancySpan_le_dSpan_evaluationField : chartDiscrepancySpan S F ≤ dSpan ℚ (evaluationField S F : Set ℂ) :=
  chartDiscrepancySpan_le.mpr fun c hc x hx h =>
    c.discrepancySpan_le_of x
      (fun _ => D_mem_dSpan (le_evaluationField S F (h (mem_range_self _))))
      (fun i j => D_mem_dSpan (samples_subset_evaluationField
        (Chart.outputs_subset_samples hc hx h (c.mem_outputs x i j))))

theorem evaluationField_dSpan (h : IsHorizontal S) (F : CF) :
    dSpan ℚ (evaluationField S F : Set ℂ) = dSpan ℚ (F : Set ℂ) ⊔ chartDiscrepancySpan S F := by
  refine le_antisymm ?_ (sup_le (dSpan_mono (le_evaluationField S F)) chartDiscrepancySpan_le_dSpan_evaluationField)
  rw [evaluationField, dSpan_acl, dSpan_adjoinSet]
  refine sup_le le_sup_left (dSpan_le.mpr ?_)
  intro z hz
  obtain ⟨c, hc, x, hx, he, ⟨i, j⟩, rfl⟩ := mem_samples.mp hz
  exact c.D_mem x ((h c hc).det x hx)
    (fun _ => Submodule.mem_sup_left (D_mem_dSpan (he (mem_range_self _))))
    ((Chart.discrepancySpan_le_spanAll hc hx he).trans le_sup_right) i j


end OAI.NumberTheory.Transcendence.IteratedPeriods
