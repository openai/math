module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Screen
import Mathlib.MeasureTheory.Measure.Sub
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume

/-!
# A measure criterion for projected costs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


open Crystal MeasureTheory
open scoped ENNReal

variable {ι : Type}

/-- A controlled subadditive capacity which is additive across
positively separated coordinate halfspaces is a measure. -/
private lemma capacity (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] (g : Set (ι → ℝ) → ℝ≥0∞)
    (mono : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → s ⊆ t → g s ≤ g t)
    (union : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → g (s ∪ t) ≤ g s + g t)
    (le : ∀ {s}, MeasurableSet s → g s ≤ μ s)
    (split : ∀ (i : ι) {p q : ℝ}, p < q → ∀ {s t}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, x i ≤ p) → (∀ x ∈ t, q ≤ x i) → g s + g t ≤ g (s ∪ t)) :
    ∃ ν : Measure (ι → ℝ), ∀ s, MeasurableSet s → ν s = g s := by
  have approx {s} (hs : MeasurableSet s) {c b : ℝ≥0∞}
      (t : ℕ → Set (ι → ℝ)) (ht : ∀ i, MeasurableSet (t i))
      (sub : ∀ i, t i ⊆ s) (lim : Tendsto (fun i => μ (t i)) atTop (𝓝 (μ s)))
      (h : ∀ i, g (t i) + c ≤ b) : g s + c ≤ b := by
    have hlim : Tendsto (fun i => (μ s - μ (t i)) + b) atTop (𝓝 b) := by

      simpa using (ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ s)) lim
        (.inl (measure_ne_top μ _))).add_const b
    apply ge_of_tendsto' hlim
    intro i
    have hu := union (hs.diff (ht i)) (ht i)
    rw [sdiff_union_of_subset (sub i)] at hu
    rw [← measure_sdiff (sub i) (ht i).nullMeasurableSet (measure_ne_top μ _)]
    refine (add_le_add hu le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add (le (hs.diff (ht i))) (h i)
  have subadd : ∀ ⦃f : ℕ → Set (ι → ℝ)⦄, (∀ i, MeasurableSet (f i)) →
      g (⋃ i, f i) ≤ ∑' i, g (f i) := by
    intro f hf
    have ht : ∀ i, MeasurableSet (accumulate f i) := by
      intro i; exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hf _
    rw [← add_zero (g _)]
    refine approx (MeasurableSet.iUnion hf) _ ht
      (fun i => iUnion₂_subset fun _ _ => subset_iUnion _ _) tendsto_measure_iUnion_accumulate ?_
    intro i
    rw [add_zero]
    apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (i + 1)))
    induction i with
    | zero => simp [accumulate_zero_nat]
    | succ i ih =>
      rw [accumulate_succ, Finset.sum_range_succ]
      exact (union (ht i) (hf _)).trans (add_le_add ih le_rfl)
  have empty : g ∅ = 0 := nonpos_iff_eq_zero.mp ((le MeasurableSet.empty).trans (measure_empty).le)
  let m := inducedOuterMeasure (P := MeasurableSet) (fun s _ => g s) MeasurableSet.empty empty

  have eq {s} (hs : MeasurableSet s) : m s = g s :=
    inducedOuterMeasure_eq' MeasurableSet.iUnion subadd mono hs
  have meas : (inferInstance : MeasurableSpace (ι → ℝ)) ≤ m.caratheodory := by
    suffices h : Measurable[m.caratheodory] (fun x => x) by exact fun s hs => h hs
    apply (@measurable_pi_iff _ _ _ m.caratheodory _ _).mpr
    intro i
    apply measurable_of_Iio
    intro q
    refine (inducedOuterMeasure_caratheodory MeasurableSet.iUnion subadd mono _).mpr ?_
    intro t ht
    let s (p) := {x : ι → ℝ | x i < p}
    have hs (p) : MeasurableSet (s p) := measurableSet_lt (measurable_pi_apply i) measurable_const
    change m (t ∩ s q) + m (t \ s q) ≤ m t
    rw [eq (ht.inter (hs _)), eq (ht.diff (hs _)), eq ht]
    obtain ⟨p, hp, lt, lim⟩ := exists_seq_strictMono_tendsto q
    refine approx (ht.inter (hs q)) (fun n => t ∩ s (p n))
      (fun _ => ht.inter (hs _))
      (fun n => inter_subset_inter_right _ fun _ hx => lt_trans hx (lt n)) ?_ ?_
    · rw [show t ∩ s q = ⋃ n, t ∩ s (p n) by
        ext x
        rw [mem_iUnion]
        refine ⟨fun ⟨hx, hr⟩ => ?_, fun ⟨n, hx, hr⟩ => ⟨hx, lt_trans hr (lt n)⟩⟩
        obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hr)).exists
        exact ⟨n,hx,hn⟩]
      exact tendsto_measure_iUnion_atTop (fun _ _ hab =>
        inter_subset_inter_right _ fun _ hx => lt_of_lt_of_le hx (hp.monotone hab))

    · intro n
      have hl := ht.inter (hs (p n))
      have hr := ht.diff (hs q)
      exact (split i (lt n) hl hr (fun x h => le_of_lt h.2) (fun _ h => not_lt.mp h.2)).trans
        (mono (hl.union hr) ht (union_subset inter_subset_left sdiff_subset))
  exact ⟨_, fun _ hs => (toMeasure_apply m meas hs).trans (eq hs)⟩

variable [Fintype ι]
variable {C : Ac} [Abel C] [EMeasured C] {X : C}

private lemma expand (s t d : Sb X) :
    (elen _).eGap (s ⊔ t) d =
      (elen _).eGap s (t ⊔ d) + (elen _).eGap t d := by
  rw [← (elen _).eGap_sup_left (s ⊔ t) le_rfl, sup_assoc,
    ← (elen _).eGap_chain le_sup_right le_sup_right,
    (elen _).eGap_sup_left _ le_rfl, (elen _).eGap_sup_left _ le_rfl]

private lemma expand_ind (s t d : Sb X) (h : (s ⊔ d) ⊓ (t ⊔ d) ≤ d) :
    (elen _).eGap s d + (elen _).eGap t d ≤ (elen _).eGap (s ⊔ t) d := by
  rw [expand]
  refine add_le_add (((elen _).eGap_anti_right s h).trans ?_) le_rfl
  rw [inf_comm, (elen _).eGap_inf_right _ le_sup_left]

variable (x : Screen ι X)

def field : Measure (ι → ℝ) := ENNReal.ofReal x.u • volume.restrict x.region

lemma region_small : volume x.region < ∞ :=
  (volume_simplex (fun _ => zero_lt_one) x.B).trans_lt ENNReal.ofReal_lt_top

lemma field_eq {s} (hs : MeasurableSet s) : field x s = ENNReal.ofReal (x.size s) := by
  rw [field, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    Screen.size, ENNReal.ofReal_mul x.u_pos.le, measureReal_def,
    ENNReal.ofReal_toReal ((measure_mono inter_subset_right).trans_lt (region_small x)).ne]


instance : IsFiniteMeasure (field x) :=
  ⟨(field_eq x MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩

/-- Readiness criterion: masks separated by a coordinate gap have disjoint
images modulo the layer cut. -/
structure Frays (d : Sb X) : Prop where
  lo : x.lo ≤ d
  hi : d ≤ x.hi
  ind (i : ι) {p q : ℝ} : p < q → ∀ {s t}, MeasurableSet s → MeasurableSet t →
    (∀ v ∈ s, v i ≤ p) → (∀ v ∈ t, q ≤ v i) →
    (x.mask s ⊔ d) ⊓ (x.mask t ⊔ d) ≤ d

variable {x} {d : Sb X}

lemma Frays.capacity_mask (p : Frays x d) :
    ∃ ν : Measure (ι → ℝ), ∀ s, MeasurableSet s → ν s = (elen _).eGap (x.mask s) d := by
  apply capacity (field x)
  · exact fun _ _ hs ht h => (elen _).eGap_mono_left (x.mono hs ht h) _
  · intro s t hs ht; rw [x.union hs ht, expand]
    exact add_le_add ((elen _).eGap_anti_right _ le_sup_right) le_rfl
  · intro s hs; rw [field_eq _ hs, ← x.eGap_mask hs]
    exact (elen _).eGap_anti_right _ p.lo
  · intro i a b h s t hs ht ha hb; rw [x.union hs ht]
    exact expand_ind _ _ _ (p.ind i h hs ht ha hb)

lemma Frays.read (p : Frays x d) :
    ∃ μ : Measure (ι → ℝ), μ ≤ field x ∧
      ∀ s, MeasurableSet s → μ s = (elen _).eGap d (x.mask sᶜ) := by
  obtain ⟨ν, hν⟩ := p.capacity_mask

  have le : ν ≤ field x := Measure.le_iff.mpr (by
    intro s hs
    rw [hν s hs, field_eq _ hs, ← x.eGap_mask hs]
    exact (elen _).eGap_anti_right _ p.lo)
  have : IsFiniteMeasure ν := ⟨(le _).trans_lt (measure_lt_top _ _)⟩
  refine ⟨field x - ν, Measure.sub_le, ?_⟩
  intro s hs
  have both : x.mask sᶜ ⊔ d ≤ x.hi := sup_le (x.le_hi hs.compl) p.hi
  have h : ν s = (elen _).eGap x.hi (x.mask sᶜ ⊔ d) := by
    apply (ENNReal.add_left_inj (measure_ne_top ν sᶜ)).mp
    rw [measure_add_measure_compl hs, hν _ MeasurableSet.univ, hν _ hs.compl,
      ← (elen _).eGap_sup_left (x.mask sᶜ) le_rfl, (elen _).eGap_chain both le_sup_right]
    rfl
  rw [Measure.sub_apply hs le, field_eq _ hs, ← x.eGap_compl hs,
    ← (elen _).eGap_chain both le_sup_left, ← h,
    ENNReal.add_sub_cancel_left (measure_ne_top _ _), sup_comm,
    (elen _).eGap_sup_left _ le_rfl]

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
