module

public import OAI.NumberTheory.Langlands.RPMeasure

/-!
# Measurable rectangles and uniqueness of restricted product measure
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)}

local notation "P" => Πʳ i, [R i, A i]

theorem exists_finset_of_cofinite {p : ι → Prop} (h : ∀ᶠ i in cofinite, p i) :
    ∃ S : Finset ι, ∀ i ∉ S, p i := by
  refine ⟨(eventually_cofinite.mp h).toFinset, ?_⟩
  simp

variable (A)

/-- The rectangle determined by a family of sets. -/
@[expose] def box (s : ∀ i, Set (R i)) : Set P := {x | ∀ i, x i ∈ s i}

theorem box_inter (s t : ∀ i, Set (R i)) :
    box A s ∩ box A t = box A (fun i => s i ∩ t i) := by ext; simp [box, forall_and]

theorem image_box {s : ∀ i, Set (R i)} (hs : ∀ᶠ i in cofinite, s i = A i) :
    (fun x : P => (x : ∀ i, R i)) '' box A s = univ.pi s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i -
    exact hx i
  · intro hy
    exact ⟨⟨y, hs.mono (fun i hi => hi.subset (hy i trivial))⟩,
      (fun i => hy i trivial), rfl⟩

open Classical in
/-- Factors for the box unrestricted on S and equal to the default A elsewhere. -/
def stageAt (S : Finset ι) (i : ι) : Set (R i) := if i ∈ S then univ else A i

variable {A} {S : Finset ι} {i : ι}

theorem stageAt_mem (hi : i ∈ S) : stageAt A S i = univ := ite_eq_left hi

theorem stageAt_notMem (hi : i ∉ S) : stageAt A S i = A i := ite_eq_right hi

variable (A)

theorem eventually_stageAt (S : Finset ι) :
    ∀ᶠ i in cofinite, stageAt A S i = A i :=
  mem_of_superset S.finite_toSet.compl_mem_cofinite fun _ hi => stageAt_notMem hi

/-- Stage allowing exceptions on a given finite set. -/
@[expose] def stage (S : Finset ι) : Set P := box A (stageAt A S)

theorem mem_stage (S : Finset ι) (x : P) :
    x ∈ stage A S ↔ ∀ i ∉ S, x i ∈ A i := by
  constructor
  · exact fun hx i hi => (stageAt_notMem hi).subset (hx i)
  · intro hx i
    by_cases hi : i ∈ S
    · rw [stageAt_mem hi]; trivial
    · rw [stageAt_notMem hi]; exact hx i hi

theorem monotone_stage : Monotone (stage A) :=
  fun _ _ h _ hx => (mem_stage ..).mpr fun i hi => (mem_stage ..).mp hx i (mt (@h _) hi)

theorem iUnion_stage : ⋃ S, stage A S = univ := by
  refine eq_univ_of_forall (fun x => ?_)
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite x.eventually
  exact mem_iUnion.mpr ⟨S, (mem_stage ..).mpr hS⟩

variable [∀ i, MeasurableSpace (R i)]

/-- Generating π-system of restricted rectangles. -/
@[expose] def boxes : Set (Set P) :=
  {U | ∃ s : ∀ i, Set (R i), (∀ i, MeasurableSet (s i)) ∧
    (∀ᶠ i in cofinite, s i = A i) ∧ U = box A s}

theorem isPiSystem_boxes : IsPiSystem (boxes A) := by
  rintro _ ⟨s, ms, hs, rfl⟩ _ ⟨t, mt, ht, rfl⟩ -
  refine ⟨_, (fun i => (ms i).inter (mt i)), ?_, box_inter ..⟩
  filter_upwards [hs, ht] with i hi hj
  rw [hi, hj, inter_self]

variable {A}

theorem measurable_stageAt (hA : ∀ i, MeasurableSet (A i)) (S : Finset ι) (i : ι) :
    MeasurableSet (stageAt A S i) := by
  unfold stageAt
  split
  · exact .univ
  · exact hA i

variable [Countable ι] [∀ i, TopologicalSpace (R i)] [∀ i, BorelSpace (R i)]

theorem measurable_box {s : ∀ i, Set (R i)} (ms : ∀ i, MeasurableSet (s i)) :
    MeasurableSet (box A s) := by
  simp only [box, ofPred_forall]
  exact MeasurableSet.iInter fun i => (continuous_eval i).measurable (ms i)

theorem measurable_stage (hA : ∀ i, MeasurableSet (A i)) (S : Finset ι) :
    MeasurableSet (stage A S) :=
  measurable_box (measurable_stageAt hA S)

section SecondCountable

variable [∀ i, SecondCountableTopology (R i)]

theorem generate_boxes (hA : ∀ i, IsOpen (A i)) :
    (inferInstance : MeasurableSpace P) = MeasurableSpace.generateFrom (boxes A) := by
  have := secondCountableTopology hA
  let B := {U : Set P | ∃ s : ∀ i, Set (R i), (∀ i, IsOpen (s i)) ∧
    (∀ᶠ i in cofinite, s i = A i) ∧ U = box A s}
  have basis : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨s, hs, hs', rfl⟩
      exact isOpen_box hA hs hs'
    · intro x U hx hU
      obtain ⟨V, hV, hxV, hV', hsub⟩ := exists_box hA (hU.mem_nhds hx)
      exact ⟨box A V, ⟨_, hV, hV', rfl⟩, hxV, hsub⟩
  apply le_antisymm
  · apply le_trans basis.borel_eq_generateFrom.le
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨s, hs, hs', rfl⟩
    exact ⟨s, (fun i => (hs i).measurableSet), hs', rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, hs, -, rfl⟩
    exact measurable_box hs

theorem measurableEmbedding_coe (hA : ∀ i, IsOpen (A i)) :
    MeasurableEmbedding (fun x : P => (x : ∀ i, R i)) := by
  let f := fun x : P => (x : ∀ i, R i)
  have hr : MeasurableSet (range f) := by
    rw [← image_univ, ← iUnion_stage A, image_iUnion]
    refine MeasurableSet.iUnion fun S => ?_
    rw [stage, image_box A (eventually_stageAt A S)]
    exact .univ_pi (measurable_stageAt (fun i => (hA i).measurableSet) _)
  have le : (inferInstance : MeasurableSpace P) ≤ MeasurableSpace.comap f inferInstance := by
    rw [generate_boxes hA]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, hs, -, rfl⟩
    refine ⟨_, .univ_pi hs, ?_⟩
    ext x
    simp [f, box]
  refine ⟨DFunLike.coe_injective, continuous_coe.measurable, fun s hs => ?_⟩
  obtain ⟨t, ht, rfl⟩ := le _ hs
  rw [image_preimage_eq_inter_range]
  exact ht.inter hr

end SecondCountable

namespace IsProductMeasure

variable {μ : (i : ι) → Measure (R i)} {ν ν' : Measure (RestrictedProduct R A cofinite)}

theorem restrict_box (h : IsProductMeasure A μ ν) {s : ∀ i, Set (R i)}
    (ms : ∀ i, MeasurableSet (s i)) (hs : ∀ᶠ i in cofinite, s i = A i) :
    IsProductMeasure A (fun i => (μ i).restrict (s i)) (ν.restrict (box A s)) := by
  intro t mt ht
  change (ν.restrict _) (box A t) = _
  rw [Measure.restrict_apply (measurable_box mt), box_inter]
  simp_rw [Measure.restrict_apply (mt _)]
  refine h _ (fun i => (mt i).inter (ms i)) ?_
  filter_upwards [hs, ht] with i hi hj
  rw [hi, hj, inter_self]

variable [∀ i, SigmaFinite (μ i)]

theorem finiteSpanningSetsIn (h : IsProductMeasure A μ ν) (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) :
    Nonempty (ν.FiniteSpanningSetsIn (boxes A)) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite hμ
  let V (T : Finset ι) (n : ℕ) (i : ι) := if i ∈ S ∪ T then spanningSets (μ i) n else A i
  have mV T n i : MeasurableSet (V T n i) := by
    unfold V
    split
    · exact measurableSet_spanningSets ..
    · exact (hA i).measurableSet
  have hV T n : ∀ᶠ i in cofinite, V T n i = A i :=
    mem_of_superset (S ∪ T).finite_toSet.compl_mem_cofinite fun i hi => ite_eq_right hi
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset ι × ℕ)
  refine ⟨⟨fun n => box A (V (f n).1 (f n).2),
    (fun _ => ⟨_, mV _ _, hV .., rfl⟩), ?_, ?_⟩⟩
  · suffices ∀ T n, ν (box A (V T n)) < ∞ from fun _ => this _ _
    intro T n
    rw [box, h _ (mV _ _) (hV ..), tprod_eq_prod (s := S ∪ T)]
    · refine ENNReal.prod_lt_top (fun i hi => ?_)
      simpa only [V, ite_eq_left hi] using measure_spanningSets_lt_top (μ i) n
    · intro i hi
      unfold V
      rw [ite_eq_right hi]
      exact hS i (mt (Finset.mem_union_left T) hi)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨T, hT⟩ := exists_finset_of_cofinite x.eventually
    have : ∀ᶠ n in atTop, ∀ i ∈ S ∪ T, x i ∈ spanningSets (μ i) n :=
      (Finset.eventually_all _).mpr fun i _ => eventually_mem_spanningSets ..
    obtain ⟨n, hn⟩ := this.exists
    obtain ⟨m, hm⟩ := hf (T, n)
    refine mem_iUnion.mpr ⟨m, ?_⟩
    rw [hm]
    intro i
    unfold V
    split
    · exact hn _ ‹_›
    · exact hT _ (mt (Finset.mem_union_right S) ‹_›)

theorem sigmaFinite (h : IsProductMeasure A μ ν) (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) : SigmaFinite ν :=
  (h.finiteSpanningSetsIn hA hμ).some.sigmaFinite

/-- Uniqueness of restricted product measure. -/
theorem unique [∀ i, SecondCountableTopology (R i)]
    (h : IsProductMeasure A μ ν) (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) (h' : IsProductMeasure A μ ν') : ν = ν' := by
  obtain ⟨s⟩ := h.finiteSpanningSetsIn hA hμ
  apply s.ext (generate_boxes hA) (isPiSystem_boxes A)
  rintro _ ⟨t, mt, ht, rfl⟩
  exact (h t mt ht).trans (h' t mt ht).symm

end IsProductMeasure

end OAI.NumberTheory.Langlands.RestrictedProduct
