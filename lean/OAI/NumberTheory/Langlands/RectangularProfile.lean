module

public import OAI.NumberTheory.Langlands.Profile.Step

/-!
# Rectangular profile

Use `Profile.bar a b hs c` for a rectangle `Ioc a b × s`, thickness `max c 0`.
Also `Profile.slab` (all labels), `Profile.colored` (no measurability proof needed).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open Set _root_.MeasureTheory

variable {G : Type*} {a b : ℝ} {s : Set G}

namespace TimeGroup

/-- Left-open right-closed rectangle. -/
def rect (a b : ℝ) (s : Set G) : Set (TimeGroup G) :=
  (Multiplicative.toAdd ⁻¹' Ioc a b) ×ˢ s

@[simp] lemma mem_rect {z : TimeGroup G} :
    z ∈ rect a b s ↔ z.1.toAdd ∈ Ioc a b ∧ z.2 ∈ s := Iff.rfl

lemma measurableSet_rect [MeasurableSpace G] (hs : MeasurableSet s) :
    MeasurableSet (rect a b s) :=
  (measurableSet_Ioc.preimage preserving_toAdd.measurable).prod hs

variable [TopologicalSpace G] [CompactSpace G]

lemma isCompact_closure_rect : IsCompact (closure (rect a b s)) := by
  rw [rect, closure_prod_eq]
  refine IsCompact.prod ?_ isClosed_closure.isCompact
  change IsCompact (closure (Ioc a b))
  exact isCompact_Icc.closure_of_subset Ioc_subset_Icc_self

variable [MeasurableSpace G] [BorelSpace G] [Group G] [IsTopologicalGroup G]

lemma kappa_rect (a b : ℝ) (s : Set G) :
    kappa G (rect a b s) = .ofReal (b - a) * (haarProb G) s := by
  rw [kappa, rect, Measure.prod_prod, preserving_toAdd.measure_preimage measurableSet_Ioc.nullMeasurableSet,
    Real.volume_Ioc]

lemma kappa_real_rect (a b : ℝ) (s : Set G) :
    (kappa G).real (rect a b s) = max (b - a) 0 * (haarProb G).real s := by
  rw [Measure.real, kappa_rect, ENNReal.toReal_mul, ENNReal.toReal_ofReal', Measure.real]

end TimeGroup

namespace Profile

open TimeGroup

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]

/-- Profile of thickness `max c 0` on `Ioc a b × s`. -/
def bar (a b : ℝ) (hs : MeasurableSet s) (c : ℝ) : Profile G :=
  strip (s := rect a b s) (measurableSet_rect hs) isCompact_closure_rect c.toNNReal

/-- Full-label bar. -/
abbrev slab (a b c : ℝ) : Profile G := bar a b MeasurableSet.univ c

/-- Colored bar (finite groups). -/
abbrev colored [DiscreteMeasurableSpace G] (a b : ℝ) (s : Set G) (c : ℝ) : Profile G :=
  bar a b (.of_discrete (s := s)) c

lemma coe_bar (a b : ℝ) (hs : MeasurableSet s) (c : ℝ) :
    (bar a b hs c).toFun = (rect a b s).indicator (fun _ => max c 0) := rfl

lemma bar_mem (hs : MeasurableSet s) (c : ℝ) {z} (hz : z ∈ rect a b s) :
    bar a b hs c z = max c 0 := by rw [coe_bar, indicator_of_mem hz]

lemma bar_notMem (hs : MeasurableSet s) (c : ℝ) {z} (hz : z ∉ rect a b s) :
    bar a b hs c z = 0 := by rw [coe_bar, indicator_of_notMem hz]

lemma step_bar (a b : ℝ) (hs : MeasurableSet s) (c : ℝ) : (bar a b hs c).Step := by
  unfold bar
  apply Step.strip
  exact (Step.mem_Ioc a b).map fun p g => p ∧ g ∈ s

variable [BorelSpace G] [Group G] [IsTopologicalGroup G]

lemma mass_bar (a b : ℝ) (hs : MeasurableSet s) (c : ℝ) :
    (bar a b hs c).mass = max (b - a) 0 * (haarProb G).real s * max c 0 := by
  rw [mass, coe_bar, integral_indicator (measurableSet_rect hs), setIntegral_const, smul_eq_mul,
    kappa_real_rect]

lemma mass_slab (a b c : ℝ) :
    (slab (G := G) a b c).mass = max (b - a) 0 * max c 0 := by
  simp [slab, mass_bar]

end Profile
end OAI.NumberTheory.Langlands
