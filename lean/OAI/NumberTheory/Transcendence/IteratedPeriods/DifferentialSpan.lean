module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Charts

/-! # Spans of comparison differentials -/

@[expose] public section
noncomputable section

open Set Filter KaehlerDifferential
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Fields

variable {S T : Set Chart} {K L : CF} {U : Submodule ℂ Forms}

namespace Chart

variable (C : Chart) (x : C.B → ℂ)

theorem discrepancySpan_le : C.discrepancySpan x ≤ U ↔ ∀ i j, C.discrepancies x i j ∈ U := by
  simp [discrepancySpan, Submodule.span_le, Set.range_subset_iff]

theorem discrepancies_mem_discrepancySpan (i j) : C.discrepancies x i j ∈ C.discrepancySpan x :=
  (C.discrepancySpan_le x).mp le_rfl i j

instance : Module.Finite ℂ (C.discrepancySpan x) :=
  Module.Finite.span_of_finite _ (finite_range _)

theorem outputs_subset {s : Set ℂ} :
    C.outputs x ⊆ s ↔ ∀ i j, C.comparison x i j ∈ s := by
  simp [outputs, Set.range_subset_iff]

theorem mem_outputs (i j) : C.comparison x i j ∈ C.outputs x :=
  (C.outputs_subset x).mp Subset.rfl i j

theorem finite_outputs : (C.outputs x).Finite :=
  finite_range _

theorem discrepancyMap_apply (δ : Tests) (i j) :
    C.discrepancyMap x δ i j = δ (C.discrepancies x i j) := rfl

theorem discrepancyMap_eq_zero (δ : Tests) :
    C.discrepancyMap x δ = 0 ↔ C.discrepancySpan x ≤ LinearMap.ker δ := by
  rw [C.discrepancySpan_le]
  exact Matrix.ext_iff.symm

theorem covariantDifferential_apply (i j) : C.covariantDifferential x i j =
    D ℚ ℂ (C.comparison x i j) + ∑ b, (C.connectionMatrix x b * C.comparison x) i j • D ℚ ℂ (x b) := rfl

theorem discrepancies_apply (i j) : C.discrepancies x i j =
    ∑ k, (C.comparison x)⁻¹ i k • C.covariantDifferential x k j := rfl

/-- Read the infinitesimal discrepancy along an arbitrary field derivation. -/
theorem discrepancyMap_eq (δ : Tests) :
    C.discrepancyMap x δ = (C.comparison x)⁻¹ * ((C.comparison x).map (fun a => δ (D ℚ ℂ a)) +
      ∑ b, δ (D ℚ ℂ (x b)) • (C.connectionMatrix x b * C.comparison x)) := by
  ext i j
  rw [C.discrepancyMap_apply, C.discrepancies_apply, Matrix.mul_apply]
  simp only [covariantDifferential_apply, map_sum, map_smul, map_add, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]

theorem covariantDifferential_eq (h : (C.comparison x).det ≠ 0) (i j) :
    C.covariantDifferential x i j = ∑ k, C.comparison x i k • C.discrepancies x k j := by
  symm
  simp_rw [discrepancies_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply]
  simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_apply]

private theorem tail_mem (i j) (hx : ∀ b, D ℚ ℂ (x b) ∈ U) :
    ∑ b, (C.connectionMatrix x b * C.comparison x) i j • D ℚ ℂ (x b) ∈ U :=
  U.sum_mem fun _ _ => U.smul_mem _ (hx _)

theorem discrepancySpan_le_of (hx : ∀ b, D ℚ ℂ (x b) ∈ U) (hc : ∀ i j, D ℚ ℂ (C.comparison x i j) ∈ U) :
    C.discrepancySpan x ≤ U := by
  refine (C.discrepancySpan_le x).mpr fun i j => ?_
  rw [C.discrepancies_apply]
  exact U.sum_mem fun _ _ => U.smul_mem _ (U.add_mem (hc _ _) (C.tail_mem x _ _ hx))

theorem D_mem (h : (C.comparison x).det ≠ 0) (hx : ∀ b, D ℚ ℂ (x b) ∈ U)
    (hW : C.discrepancySpan x ≤ U) (i j) :
    D ℚ ℂ (C.comparison x i j) ∈ U := by
  have : C.covariantDifferential x i j ∈ U := by
    rw [C.covariantDifferential_eq x h]
    exact U.sum_mem fun _ _ => U.smul_mem _ (hW (C.discrepancies_mem_discrepancySpan x _ _))
  rw [C.covariantDifferential_apply] at this
  simpa using U.sub_mem this (C.tail_mem x i j hx)

end Chart

namespace Panel

variable {P : Panel}

theorem In.mono (h : P.In S) (h' : S ⊆ T) : P.In T := fun i => h' (h i)

variable (P) (Q : Panel) (x : P.Base)

theorem inputs_subset {s : Set ℂ} :
    P.inputs x ⊆ s ↔ ∀ i b, x i b ∈ s := by
  rw [inputs, Set.range_subset_iff]
  exact ⟨fun h i b => h ⟨i, b⟩, fun h ib => h ib.1 ib.2⟩

theorem mem_inputs (i b) : x i b ∈ P.inputs x :=
  (P.inputs_subset x).mp Subset.rfl i b

theorem finite_inputs : (P.inputs x).Finite :=
  finite_range _

theorem outputs_subset {s : Set ℂ} :
    P.outputs x ⊆ s ↔ ∀ i j k, (P.chart i).comparison (x i) j k ∈ s := by
  simp [outputs, iUnion_subset_iff, Chart.outputs_subset]

theorem mem_outputs (i j k) : (P.chart i).comparison (x i) j k ∈ P.outputs x :=
  (P.outputs_subset x).mp Subset.rfl i j k

theorem finite_outputs : (P.outputs x).Finite :=
  finite_iUnion fun i => (P.chart i).finite_outputs (x i)

theorem discrepancySpan_le :
    P.discrepancySpan x ≤ U ↔ ∀ i, (P.chart i).discrepancySpan (x i) ≤ U :=
  iSup_le_iff

theorem chart_discrepancySpan_le (i) : (P.chart i).discrepancySpan (x i) ≤ P.discrepancySpan x :=
  (P.discrepancySpan_le x).mp le_rfl i

theorem discrepancies_mem_discrepancySpan (i j k) : (P.chart i).discrepancies (x i) j k ∈ P.discrepancySpan x :=
  P.chart_discrepancySpan_le x i ((P.chart i).discrepancies_mem_discrepancySpan _ j k)

theorem discrepancyMap_apply (δ : Tests) (i) :
    P.discrepancyMap x δ i = (P.chart i).discrepancyMap (x i) δ := rfl

theorem discrepancyMap_eq_zero (δ : Tests) :
    P.discrepancyMap x δ = 0 ↔ P.discrepancySpan x ≤ LinearMap.ker δ := by
  simp [funext_iff, discrepancyMap_apply, discrepancySpan_le, Chart.discrepancyMap_eq_zero]

theorem ker_discrepancyMap :
    LinearMap.ker (P.discrepancyMap x) = (P.discrepancySpan x).dualAnnihilator := by
  ext δ
  rw [LinearMap.mem_ker, discrepancyMap_eq_zero, Submodule.mem_dualAnnihilator]
  rfl

instance : Module.Finite ℂ (P.discrepancySpan x) := by
  refine Module.Finite.iff_fg.mpr (Submodule.fg_iSup _ fun i => ?_)
  exact Module.Finite.iff_fg.mp inferInstance

theorem finrank_image :
    Module.finrank ℂ (P.image x) = Module.finrank ℂ (P.discrepancySpan x) := by
  unfold image
  rw [← (P.discrepancyMap x).quotKerEquivRange.finrank_eq, P.ker_discrepancyMap]
  exact (Subspace.quotAnnihilatorEquiv (P.discrepancySpan x)).finrank_eq.trans Subspace.dual_finrank_eq

theorem discrepancySpan_le_dSpan :
    P.discrepancySpan x ≤ dSpan ℚ (P.inputs x ∪ P.outputs x) :=
  (P.discrepancySpan_le x).mpr fun i => (P.chart i).discrepancySpan_le_of _
    (fun _ => D_mem_dSpan (Or.inl (P.mem_inputs x i _)))
    (fun _ _ => D_mem_dSpan (Or.inr (P.mem_outputs x i _ _)))

/-- Adjoining discrepancy forms is the same as adjoining output differentials,
once the inputs' differentials are included. -/
theorem dSpan_inputs_sup_W (h : ∀ i, ((P.chart i).comparison (x i)).det ≠ 0) :
    dSpan ℚ (P.inputs x) ⊔ P.discrepancySpan x = dSpan ℚ (P.inputs x ∪ P.outputs x) := by
  refine le_antisymm (sup_le (dSpan_mono subset_union_left) (P.discrepancySpan_le_dSpan x)) ?_
  rw [dSpan_union]
  refine sup_le le_sup_left (dSpan_le.mpr ?_)
  intro z hz
  obtain ⟨i, hz⟩ := mem_iUnion.mp hz
  obtain ⟨⟨j, k⟩, rfl⟩ := hz
  exact (P.chart i).D_mem _ (h i)
    (fun _ => Submodule.mem_sup_left (D_mem_dSpan (P.mem_inputs x i _)))
    ((P.chart_discrepancySpan_le x i).trans le_sup_right) _ _

/-! ## Empty, singleton, join -/

@[simp] theorem empty_in : empty.In S :=
  fun i => Empty.elim i

@[simp] theorem empty_mem_dom (z : empty.Base) : z ∈ empty.dom :=
  fun i => Empty.elim i

@[simp] theorem empty_inputs (z : empty.Base) : empty.inputs z = ∅ :=
  subset_empty_iff.mp <| (inputs_subset ..).mpr (fun i => Empty.elim i)

@[simp] theorem empty_outputs (z : empty.Base) : empty.outputs z = ∅ :=
  subset_empty_iff.mp <| (outputs_subset ..).mpr (fun i => Empty.elim i)

@[simp] theorem empty_W (z : empty.Base) : empty.discrepancySpan z = ⊥ :=
  bot_unique <| (empty.discrepancySpan_le z).mpr (fun i => Empty.elim i)

section

variable (C : Chart) (z : (unit C).Base)

@[simp] theorem unit_in : (unit C).In S ↔ C ∈ S :=
  ⟨(· ()), fun h => fun | () => h⟩

@[simp] theorem unit_mem_dom : z ∈ (unit C).dom ↔ z () ∈ C.dom :=
  ⟨(· ()), fun h => fun | () => h⟩

@[simp] theorem unit_inputs : (unit C).inputs z = range (z ()) := by
  apply Subset.antisymm
  · exact ((unit C).inputs_subset z).mpr (fun | () => mem_range_self)
  · exact range_subset_iff.mpr ((unit C).mem_inputs z ())

@[simp] theorem unit_outputs : (unit C).outputs z = C.outputs (z ()) := by
  exact Subset.antisymm (iUnion_subset (fun | () => Subset.rfl)) (fun _ h => mem_iUnion.mpr ⟨(), h⟩)

@[simp] theorem unit_W : (unit C).discrepancySpan z = C.discrepancySpan (z ()) :=
  le_antisymm (iSup_le (fun | () => le_rfl)) ((unit C).chart_discrepancySpan_le z ())

end

variable (y : Q.Base)

@[simp] theorem append_in :
    (P.append Q).In S ↔ P.In S ∧ Q.In S :=
  ⟨fun h => ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩, fun ⟨h, g⟩ => Sum.rec h g⟩

@[simp] theorem join_mem_dom :
    P.join Q x y ∈ (P.append Q).dom ↔ x ∈ P.dom ∧ y ∈ Q.dom :=
  ⟨fun h => ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩, fun ⟨h, g⟩ => Sum.rec h g⟩

@[simp] theorem inputs_join :
    (P.append Q).inputs (P.join Q x y) = P.inputs x ∪ Q.inputs y := by
  apply Subset.antisymm
  · rw [inputs_subset]
    exact Sum.rec (fun i b => Or.inl (P.mem_inputs x i b))
      (fun i b => Or.inr (Q.mem_inputs y i b))
  · rw [union_subset_iff, inputs_subset, inputs_subset]
    exact ⟨fun i => (P.append Q).mem_inputs (P.join Q x y) (Sum.inl i),
      fun i => (P.append Q).mem_inputs (P.join Q x y) (Sum.inr i)⟩

@[simp] theorem outputs_join :
    (P.append Q).outputs (P.join Q x y) = P.outputs x ∪ Q.outputs y := by
  apply Subset.antisymm
  · rw [outputs_subset]
    exact Sum.rec (fun i j k => Or.inl (P.mem_outputs x i j k))
      (fun i j k => Or.inr (Q.mem_outputs y i j k))
  · rw [union_subset_iff, outputs_subset, outputs_subset]
    exact ⟨fun i => (P.append Q).mem_outputs (P.join Q x y) (Sum.inl i),
      fun i => (P.append Q).mem_outputs (P.join Q x y) (Sum.inr i)⟩

@[simp] theorem W_join :
    (P.append Q).discrepancySpan (P.join Q x y) = P.discrepancySpan x ⊔ Q.discrepancySpan y := by
  apply le_antisymm
  · rw [discrepancySpan_le]
    exact Sum.rec (fun i => (P.chart_discrepancySpan_le x i).trans le_sup_left)
      (fun i => (Q.chart_discrepancySpan_le y i).trans le_sup_right)
  · rw [sup_le_iff, P.discrepancySpan_le, Q.discrepancySpan_le]
    exact ⟨fun i => (P.append Q).chart_discrepancySpan_le (P.join Q x y) (Sum.inl i),
      fun i => (P.append Q).chart_discrepancySpan_le (P.join Q x y) (Sum.inr i)⟩

theorem discrepancyMap_join_left (δ : Tests) (i) :
    (P.append Q).discrepancyMap (P.join Q x y) δ (Sum.inl i) = P.discrepancyMap x δ i := rfl

theorem discrepancyMap_join_right (δ : Tests) (i) :
    (P.append Q).discrepancyMap (P.join Q x y) δ (Sum.inr i) = Q.discrepancyMap y δ i := rfl

end Panel

/-! ## The total span as a directed union of panel spans -/

theorem chartDiscrepancySpan_le :
    chartDiscrepancySpan S K ≤ U ↔
    ∀ C ∈ S, ∀ x ∈ C.dom, range x ⊆ (K : Set ℂ) → C.discrepancySpan x ≤ U := by
  simp only [chartDiscrepancySpan, iSup_le_iff]

theorem Chart.discrepancySpan_le_spanAll {C : Chart} (hc : C ∈ S)
    {x} (hx : x ∈ C.dom) (h : range x ⊆ (K : Set ℂ)) :
    C.discrepancySpan x ≤ chartDiscrepancySpan S K :=
  chartDiscrepancySpan_le.mp le_rfl C hc x hx h

theorem Panel.discrepancySpan_le_spanAll {P : Panel} (hp : P.In S)
    {x} (hx : x ∈ P.dom) (h : P.inputs x ⊆ (K : Set ℂ)) :
    P.discrepancySpan x ≤ chartDiscrepancySpan S K :=
  (P.discrepancySpan_le x).mpr fun i =>
    Chart.discrepancySpan_le_spanAll (hp i) (hx i)
      (range_subset_iff.mpr ((P.inputs_subset x).mp h i))

theorem chartDiscrepancySpan_mono (h : S ⊆ T) (hk : K ≤ L) :
    chartDiscrepancySpan S K ≤ chartDiscrepancySpan T L :=
  chartDiscrepancySpan_le.mpr fun _ hc _ hx hxK =>
    Chart.discrepancySpan_le_spanAll (h hc) hx (hxK.trans hk)

/-- A finite sample witnessing membership in the discrepancy span. -/
structure Sample (S : Set Chart) (K : CF) where
  panel : Panel
  inside : panel.In S
  x : panel.Base
  mem : x ∈ panel.dom
  over : panel.inputs x ⊆ (K : Set ℂ)

instance : Nonempty (Sample S K) :=
  ⟨{ panel := Panel.empty
     inside := Panel.empty_in
     x := 0
     mem := Panel.empty_mem_dom _
     over := by simp }⟩

theorem Sample.directed (S : Set Chart) (K : CF) :
    Directed (· ≤ ·) (fun r : Sample S K => r.panel.discrepancySpan r.x) := by
  rintro ⟨P, hp, x, hx, hxK⟩ ⟨Q, hq, y, hy, hyK⟩
  refine ⟨⟨P.append Q, (P.append_in Q).mpr ⟨hp, hq⟩,
    P.join Q x y, (P.join_mem_dom Q x y).mpr ⟨hx, hy⟩,
    by rw [P.inputs_join]; exact union_subset hxK hyK⟩, ?_⟩
  simp only [Panel.W_join]
  exact ⟨le_sup_left, le_sup_right⟩

theorem chartDiscrepancySpan_eq_iSup (S : Set Chart) (K : CF) :
    chartDiscrepancySpan S K = ⨆ r : Sample S K, r.panel.discrepancySpan r.x := by
  refine le_antisymm ?_
    (iSup_le fun r => Panel.discrepancySpan_le_spanAll r.inside r.mem r.over)
  refine chartDiscrepancySpan_le.mpr (fun C hc x hx hxK => ?_)
  let r : Sample S K :=
    ⟨Panel.unit C, (Panel.unit_in C).mpr hc,
      fun | () => x,
      (Panel.unit_mem_dom _ _).mpr hx, by rw [Panel.unit_inputs]; exact hxK⟩
  have : r.panel.discrepancySpan r.x = C.discrepancySpan x := Panel.unit_W C r.x
  rw [← this]
  exact le_iSup (fun r : Sample S K => r.panel.discrepancySpan r.x) r

theorem mem_spanAll {η : Forms} :
    η ∈ chartDiscrepancySpan S K ↔
    ∃ P : Panel, P.In S ∧ ∃ x ∈ P.dom, P.inputs x ⊆ (K : Set ℂ) ∧ η ∈ P.discrepancySpan x := by
  constructor
  · rw [chartDiscrepancySpan_eq_iSup, Submodule.mem_iSup_of_directed _ (Sample.directed S K)]
    exact fun ⟨r, h⟩ => ⟨_, r.inside, _, r.mem, r.over, h⟩
  · exact fun ⟨_, hp, _, hx, hxK, h⟩ => Panel.discrepancySpan_le_spanAll hp hx hxK h

theorem finite_mem_spanAll {ι : Type*} [Finite ι] (η : ι → Forms)
    (h : ∀ i, η i ∈ chartDiscrepancySpan S K) :
    ∃ P : Panel, P.In S ∧ ∃ x ∈ P.dom, P.inputs x ⊆ (K : Set ℂ) ∧ ∀ i, η i ∈ P.discrepancySpan x := by
  simp_rw [chartDiscrepancySpan_eq_iSup S K,
    Submodule.mem_iSup_of_directed _ (Sample.directed S K)] at h
  choose r hr using h
  obtain ⟨t, h⟩ := (Sample.directed S K).finite_le r
  exact ⟨_, t.inside, _, t.mem, t.over, fun i => h i (hr i)⟩

theorem IsHorizontal.mono (h : IsHorizontal S) (h' : T ⊆ S) : IsHorizontal T :=
  fun _ hc => h _ (h' hc)

theorem Propagates.mono (h : Propagates S) (h' : T ⊆ S) : Propagates T :=
  fun P hp => h P (hp.mono h')

theorem Coherent.mono (h : Coherent S) (h' : T ⊆ S) : Coherent T :=
  ⟨h.horizontal.mono h', h.propagates.mono h',
    fun P hp => h.bracket P (hp.mono h'), fun P hp => h.galois P (hp.mono h')⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
