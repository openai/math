module

public import OAI.NumberTheory.Langlands.Profile.Cell
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.Profile.Thin

/-! Cell and layer basics. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile.Cell

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

variable {U V : Cell G} {a b : ℝ} {z : TimeGroup G}

/-- A measurable subset of a cell. -/
def subcell (U : Cell G) {s : Set (TimeGroup G)} (hs : MeasurableSet s) (h : s ⊆ U) : Cell G :=
  ⟨s, hs, U.compact.of_isClosed_subset isClosed_closure (closure_mono h)⟩

instance : Lattice (Cell G) where
  sup U V :=
    ⟨_, U.measurableSet.union V.measurableSet,
      by rw [closure_union]; exact U.compact.union V.compact⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf U V := U.subcell (U.measurableSet.inter V.measurableSet) Set.inter_subset_left
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance : Bot (Cell G) where
  bot := ⟨∅, MeasurableSet.empty, by simp⟩

instance : OrderBot (Cell G) where
  bot_le _ := Set.empty_subset _

@[simp] lemma coe_sup (U V : Cell G) :
    ((U ⊔ V : Cell G) : Set (TimeGroup G)) = (U : Set (TimeGroup G)) ∪ V := rfl
@[simp] lemma coe_inf (U V : Cell G) :
    ((U ⊓ V : Cell G) : Set (TimeGroup G)) = (U : Set (TimeGroup G)) ∩ V := rfl
@[simp] lemma coe_bot :
    ((⊥ : Cell G) : Set (TimeGroup G)) = ∅ := rfl

lemma layer_mem (hz : z ∈ U) (a : ℝ) : U.layer a z = max a 0 :=
  Set.indicator_of_mem hz (fun _ => max a 0)

lemma layer_mem' (hz : z ∈ U) (ha : 0 ≤ a) : U.layer a z = a := by
  rw [layer_mem hz, max_eq_left ha]

lemma layer_notMem (hz : z ∉ U) (a : ℝ) : U.layer a z = 0 :=
  Set.indicator_of_notMem hz (fun _ => max a 0)

lemma support_layer (U : Cell G) (a : ℝ) : Function.support (U.layer a) ⊆ U :=
  fun _ hz => not_not.mp fun h => hz (layer_notMem h a)

lemma layer_apply_le (U : Cell G) (ha : 0 ≤ a) (z) : U.layer a z ≤ a := by
  by_cases hz : z ∈ U
  · rw [layer_mem' hz ha]
  rw [layer_notMem hz]
  exact ha

@[simp] lemma layer_zero (U : Cell G) : U.layer 0 = 0 := by ext; simp [coe_layer]

lemma layer_le {f : Profile G} : U.layer a ≤ f ↔ ∀ z ∈ U, a ≤ f z := by
  constructor
  · intro h z hz
    exact (le_max_left a 0).trans ((layer_mem hz a).ge.trans (h z))
  intro h z
  by_cases hz : z ∈ U
  · rw [layer_mem hz]
    exact max_le (h z hz) (f.nonneg _)
  rw [layer_notMem hz]
  exact f.nonneg _

lemma layer_mono (h : U ≤ V) (hab : a ≤ b) : U.layer a ≤ V.layer b :=
  layer_le.mpr fun _ hz => hab.trans ((le_max_left b 0).trans (layer_mem (h hz) b).ge)

lemma layer_sup (U V : Cell G) (a : ℝ) :
    (U ⊔ V).layer a = U.layer a ⊔ V.layer a := by
  apply le_antisymm
  · apply layer_le.mpr
    rintro z (hz|hz)
    · rw [sup_apply, layer_mem hz]
      exact le_max_of_le_left (le_max_left ..)
    · rw [sup_apply, layer_mem hz]
      exact le_max_of_le_right (le_max_left ..)
  exact sup_le (layer_mono le_sup_left le_rfl) (layer_mono le_sup_right le_rfl)

lemma layer_add (U : Cell G) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    U.layer (a + b) = U.layer a + U.layer b := by
  ext z
  rw [add_apply]
  by_cases hz : z ∈ U
  · rw [layer_mem' hz (add_nonneg ha hb), layer_mem' hz ha, layer_mem' hz hb]
  rw [layer_notMem hz, layer_notMem hz, layer_notMem hz, add_zero]

lemma lsc_layer (hU : IsOpen (U : Set (TimeGroup G))) (a : ℝ) :
    LowerSemicontinuous (U.layer a) := by
  rw [coe_layer]
  exact hU.lowerSemicontinuous_indicator (le_max_right ..)

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

/-- Right translate. -/
def right (U : Cell G) (z : TimeGroup G) : Cell G :=
  let e := Homeomorph.mulRight z⁻¹
  ⟨e ⁻¹' U, U.measurableSet_coe.preimage e.continuous.measurable,
    by rw [← e.preimage_closure]; exact e.isCompact_preimage.mpr U.compact⟩

lemma layer_right (U : Cell G) (a : ℝ) (z : TimeGroup G) :
    (U.right z).layer a = (U.layer a).right z := by ext; rfl

lemma mem_right (x : TimeGroup G) : z ∈ U.right x ↔ z * x⁻¹ ∈ U := Iff.rfl

variable [CompactSpace G]

/-- Measure of a cell. -/
def size (U : Cell G) : ℝ := (kappa G).real U

lemma size_nonneg (U : Cell G) : 0 ≤ U.size := measureReal_nonneg

lemma measure_lt_top (U : Cell G) : kappa G (U : Set (TimeGroup G)) < ⊤ :=
  (measure_mono subset_closure).trans_lt U.compact_coe.measure_lt_top

lemma mass_layer (U : Cell G) (ha : 0 ≤ a) : (U.layer a).mass = U.size * a := by
  rw [layer, mass_strip, Real.coe_toNNReal _ ha, size]

variable [T2Space G] [SecondCountableTopology G]

lemma exists_mem {s : Set (TimeGroup G)} (hs : s ∈ 𝓝 z) :
    ∃ U : Cell G, z ∈ U ∧ IsOpen (U : Set (TimeGroup G)) ∧
      closure (U : Set (TimeGroup G)) ⊆ s ∧ 0 < U.size := by
  obtain ⟨t,ht,ho,hz⟩ := mem_nhds_iff.mp hs
  obtain ⟨K,hK,hz,hKs⟩ := exists_compact_subset ho hz
  have hle := closure_minimal interior_subset hK.isClosed
  let U : Cell G := ⟨interior K, isOpen_interior.measurableSet,
    hK.of_isClosed_subset isClosed_closure hle⟩
  exact ⟨U, hz, isOpen_interior, hle.trans (hKs.trans ht), ENNReal.toReal_pos
    (isOpen_interior.measure_pos _ ⟨_,hz⟩).ne' U.measure_lt_top.ne⟩

/-- Arbitrarily thin cell-layer requests with prescribed total mass upon repetition. -/
lemma exists_repeat_layer {P : Profile G → Prop} (hP : ∀ᶠ f in thin G, P f)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) :
    ∃ (U : Cell G) (t : ℝ) (n : ℕ), IsOpen (U : Set (TimeGroup G)) ∧ 0 ≤ t ∧
      n * (U.layer t).mass = b ∧ (U.layer t).mass ≤ ε ∧ P (U.layer t) := by
  obtain ⟨s, hs, c, hc, h⟩ := eventually_thin.mp hP
  obtain ⟨U, _, hU, hUs, hp⟩ := exists_mem hs
  obtain ⟨n,hn⟩ := exists_nat_gt (max (b / ε) (b / (c * U.size)))
  have h1 := lt_of_le_of_lt (le_max_left ..) hn
  have hn' : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hb hε.le) h1
  let t := b / n / U.size
  have ht : 0 ≤ t := div_nonneg (div_nonneg hb hn'.le) hp.le
  have htc : t ≤ c := by
    rw [show t = b / n / U.size from rfl, div_le_iff₀ hp, div_le_iff₀' hn', ← div_le_iff₀ (mul_pos hc hp)]
    exact (le_max_right ..).trans hn.le
  have hm : (U.layer t).mass = b / n := by rw [U.mass_layer ht]; exact mul_div_cancel₀ _ hp.ne'
  refine ⟨U,t,n,hU,ht,by rw [hm,mul_div_cancel₀ _ hn'.ne'], ?_, h _ ?_⟩
  · rw [hm, div_le_iff₀' hn', ← div_le_iff₀ hε]
    exact h1.le
  · exact thin_one.mpr ⟨(U.support_layer t).trans (subset_closure.trans hUs),
      fun _ => (U.layer_apply_le ht _).trans htc⟩

end OAI.NumberTheory.Langlands.Profile.Cell
