module

public import OAI.NumberTheory.Langlands.Jordan
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.UrysohnsLemma

/-!
# Subdivision lemmas

Jordan masks refine any open cover locally on compact sets.
-/

namespace OAI.NumberTheory.Langlands.Jordan

open MeasureTheory Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  (μ : Measure X) [SFinite μ]

public lemma exists_between {K V : Set X} (hk : IsCompact K) (hv : IsOpen V) (h : K ⊆ V) :
    ∃ s : Jordan μ, IsOpen (s : Set X) ∧ K ⊆ s ∧ closure (s : Set X) ⊆ V := by
  obtain ⟨f, hfk, hc, hsub, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hk hv h
  have cnt : {t : ℝ | 0 < μ (f ⁻¹' {t})}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion
      (fun t ↦ (isClosed_singleton.preimage f.continuous).measurableSet)
      fun _ _ h' ↦ (disjoint_singleton.mpr h').preimage _
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ := (cnt.dense_compl ℝ).inter_open_nonempty (Ioo 0 1) isOpen_Ioo
    (nonempty_Ioo.mpr zero_lt_one)
  have ht' : μ (f ⁻¹' {t}) = 0 := le_bot_iff.mp (not_lt.mp ht)
  have ho : IsOpen (f ⁻¹' Ioi t) := isOpen_Ioi.preimage f.continuous
  have hs : closure (f ⁻¹' Ioi t) ⊆ tsupport f := closure_mono fun x hx ↦ (lt_trans t0 hx).ne'
  have hn : μ (frontier (f ⁻¹' Ioi t)) = 0 :=
    measure_mono_null (f.continuous.frontier_preimage_subset _) (by rwa [frontier_Ioi])
  exact ⟨⟨_, ⟨⟨ho.measurableSet, hn⟩, hc.of_isClosed_subset isClosed_closure hs⟩⟩,
    ho, fun x hx ↦ show t < f x from lt_of_lt_of_eq t1 (hfk hx).symm, hs.trans hsub⟩

public lemma exists_open {x : X} {V : Set X} (h : V ∈ 𝓝 x) :
    ∃ s : Jordan μ, IsOpen (s : Set X) ∧ x ∈ s ∧ closure (s : Set X) ⊆ V := by
  obtain ⟨s, ho, hx, hv⟩ := exists_between μ isCompact_singleton isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr h))
  exact ⟨s, ho, singleton_subset_iff.mp hx, hv.trans interior_subset⟩

variable {μ}

omit [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X] [SFinite μ] in
public lemma nonempty {s : Jordan μ} : (s : Set X).Nonempty ↔ s ≠ ⊥ := by
  rw [Ne, ← SetLike.coe_set_eq, coe_bot, nonempty_iff_ne_empty]

/-- Eventually each part (even its closure) lies in one member of a cover. -/
public lemma eventually_small (Ω : Jordan μ) (V : X → Set X)
    (h : ∀ x ∈ closure (Ω : Set X), V x ∈ 𝓝 x) :
    ∀ᶠ p : Finpartition Ω in atBot, ∀ s ∈ p.parts, ∃ x ∈ closure (Ω : Set X),
      closure (s : Set X) ⊆ V x := by
  let : Nonempty (Jordan μ) := ⟨⊥⟩
  choose! U ho hx hv using fun x hx ↦ exists_open μ (h x hx)
  obtain ⟨t, ht, cover⟩ := Ω.isJordan.compact.elim_nhds_subcover (fun x ↦ (U x : Set X))
    (fun x h' ↦ (ho x h').mem_nhds (hx x h'))
  filter_upwards [(eventually_all_finset t).mpr
    (fun x _ ↦ Mask.eventually_decides Ω (U x))] with p hp s hs
  obtain ⟨y, hy⟩ := nonempty.mpr (p.ne_bot hs)
  obtain ⟨x, xt, hy'⟩ := mem_iUnion₂.mp (cover (subset_closure (p.le hs hy)))
  refine ⟨x, ht x xt, (closure_mono ?_).trans (hv x (ht x xt))⟩
  exact (hp x xt s hs).resolve_right
    (fun h' ↦ disjoint_left.mp (disjoint.mp h') hy hy')

end OAI.NumberTheory.Langlands.Jordan
