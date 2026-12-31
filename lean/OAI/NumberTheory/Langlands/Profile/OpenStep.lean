module

public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.Profile.Shadow

/-!
# Lower semicontinuous steps at finite levels

Paper II O7–12 steps use lsc representatives rather than half-open bars.
Take finite maxima of single-color positive constant legs (open interval
indicators times a constant), also allowing downward jumps at partition points.
This covers any compact step with lsc conventions: the finitely many
open-cell indicators times heights; to achieve a positive value also
at an intermediate breakpoint, include that constant over both adjacent
cells and the breakpoint.

Finite group G intended.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open MeasureTheory.Langlands Langlands

open Set Multiplicative Langlands.TimeGroup _root_.MeasureTheory

variable {G : Type*}

def legSet (a b : ℝ) (g : G) : Set (TimeGroup G) :=
  (toAdd ⁻¹' Ioo a b) ×ˢ {g}

variable [TopologicalSpace G] [DiscreteTopology G]

lemma isOpen_legSet (a b : ℝ) (g : G) : IsOpen (legSet a b g) :=
  (isOpen_Ioo.preimage continuous_id.toAdd).prod (isOpen_discrete _)

lemma closure_legSet {a b : ℝ} (h : a < b) (g : G) :
    closure (legSet a b g) = (toAdd ⁻¹' Icc a b) ×ˢ {g} := by
  rw [legSet, closure_prod_eq, closure_singleton]
  exact congrArg (fun s : Set ℝ => (toAdd ⁻¹' s) ×ˢ {g}) (closure_Ioo h.ne)

lemma compact_legSet (a b : ℝ) (g : G) :
    IsCompact (closure (legSet a b g)) := by
  rw [legSet, closure_prod_eq, closure_singleton]
  refine IsCompact.prod ?_ isCompact_singleton
  change IsCompact (closure (Ioo a b))
  exact isCompact_Icc.closure_of_subset Ioo_subset_Icc_self

variable [MeasurableSpace G] [BorelSpace G]

def openLeg (a b : ℝ) (g : G) (c : ℝ) : Profile G :=
  strip (isOpen_legSet a b g).measurableSet (compact_legSet a b g) c.toNNReal

/-- Finite-color compact step with lsc conventions. -/
inductive OpenStep : Profile G → Prop
  | zero : OpenStep 0
  | leg {a b c : ℝ} {g} (hab : a < b) (hc : 0 < c) : OpenStep (openLeg a b g c)
  | sup {f g} (hf : OpenStep f) (hg : OpenStep g) : OpenStep (f ⊔ g)

variable {a b c : ℝ} {g : G}

lemma coe_openLeg :
    (openLeg a b g c).toFun = (legSet a b g).indicator (fun _ => max c 0) := rfl

lemma openLeg_of_mem {z} (hz : z ∈ legSet a b g) (hc : 0 ≤ c) :
    openLeg a b g c z = c := by
  rw [coe_openLeg, indicator_of_mem hz, max_eq_left hc]

lemma le_of_mem_shadow_leg {p} (hp : p ∈ (openLeg a b g c).shadow) (hc : 0 ≤ c) :
    p.2 ≤ c ∧ p.1.1.toAdd ∈ Icc a b ∧ p.1.2 = g := by
  have hs : IsClosed {p : TimeGroup G × ℝ |
      p.2 ≤ c ∧ p.1.1.toAdd ∈ Icc a b ∧ p.1.2 = g} :=
    (isClosed_le continuous_snd continuous_const).inter
      ((isClosed_Icc.preimage continuous_fst.fst.toAdd).inter
        (isClosed_eq continuous_fst.snd continuous_const))
  refine closure_minimal (s := (openLeg a b g c).subgraph) ?_ hs hp
  rintro p ⟨hpos, _, hle⟩
  have hz : p.1 ∈ legSet a b g := by
    by_contra hx
    rw [coe_openLeg, indicator_of_notMem hx] at hpos
    exact lt_irrefl _ hpos
  rw [openLeg_of_mem hz hc] at hle
  exact ⟨hle, Ioo_subset_Icc_self hz.1, hz.2⟩

lemma support_openLeg (hc : 0 < c) :
    Function.support (openLeg a b g c) = legSet a b g := by
  ext z
  rw [Function.mem_support, coe_openLeg, max_eq_left hc.le, indicator]
  split
  · exact iff_of_true hc.ne' ‹_›
  · exact iff_of_false (not_not.mpr rfl) ‹_›

lemma tsupport_openLeg (h : a < b) (hc : 0 < c) :
    tsupport (openLeg a b g c) = (toAdd ⁻¹' Icc a b) ×ˢ {g} := by
  rw [tsupport, support_openLeg hc, closure_legSet h]

lemma lsc_openLeg : LowerSemicontinuous (openLeg a b g c) :=
  (isOpen_legSet ..).lowerSemicontinuous_indicator (le_max_right c 0)

lemma OpenStep.lsc {f : Profile G} (hf : f.OpenStep) : LowerSemicontinuous f := by
  induction hf with
  | zero => exact lowerSemicontinuous_const
  | leg => exact lsc_openLeg
  | sup _ _ ih jk => exact ih.sup jk

lemma OpenStep.exists_leg {f : Profile G} (hf : f.OpenStep)
    {z} (hz : z ∈ tsupport f) :
    ∃ a b c, a < b ∧ 0 < c ∧ z.1.toAdd ∈ Icc a b ∧ openLeg a b z.2 c ≤ f := by
  induction hf with
  | zero => rw [coe_zero, tsupport_zero] at hz; exact hz.elim
  | leg hab hc =>
    rw [tsupport_openLeg hab hc] at hz
    exact ⟨_,_,_,hab,hc,hz.1,by rw [mem_singleton_iff.mp hz.2]⟩
  | @sup f g _ _ ih jk =>
    have hzu : z ∈ tsupport f ∪ tsupport g := by
      refine closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g)) hz
      intro x hx
      rw [Function.mem_support, sup_apply] at hx
      rcases le_total (f x) (g x) with h|h
      · exact .inr (subset_tsupport g (by rwa [sup_eq_right.mpr h] at hx))
      · exact .inl (subset_tsupport f (by rwa [sup_eq_left.mpr h] at hx))
    rcases hzu with hz|hz
    · obtain ⟨_,_,_,hab,hc,ht,hl⟩ := ih hz
      exact ⟨_,_,_,hab,hc,ht,hl.trans le_sup_left⟩
    · obtain ⟨_,_,_,hab,hc,ht,hl⟩ := jk hz
      exact ⟨_,_,_,hab,hc,ht,hl.trans le_sup_right⟩

variable [Group G] [Finite G]

lemma openLeg_ae_colored :
    (openLeg a b g c).toFun =ᵐ[kappa G] (colored a b {g} c).toFun := by
  have h : ∀ᵐ z ∂kappa G, z.1.toAdd ≠ b :=
    Measure.quasiMeasurePreserving_fst.ae
      (preserving_toAdd.quasiMeasurePreserving.ae (Measure.ae_ne volume b))
  filter_upwards [h] with z hz
  have he : z ∈ legSet a b g ↔ z ∈ rect a b {g} :=
    and_congr_left' (and_congr_right' (lt_iff_le_and_ne.trans (and_iff_left hz)))
  rw [coe_openLeg, colored, coe_bar, indicator, indicator]
  classical
  exact if_congr he rfl rfl

lemma mass_openLeg :
    (openLeg a b g c).mass = max (b-a) 0 * (haarProb G).real {g} * max c 0 := by
  rw [mass, integral_congr_ae openLeg_ae_colored]
  exact mass_bar ..

lemma mass_openLeg_pos (hab : a < b) (hc : 0 < c) :
    0 < (openLeg a b g c).mass := by
  rw [mass_openLeg]
  apply mul_pos _ (lt_max_of_lt_left hc)
  refine mul_pos (lt_max_of_lt_left (sub_pos.mpr hab)) ?_
  exact ENNReal.toReal_pos
    ((isOpen_discrete _).measure_pos _ (singleton_nonempty g)).ne' (measure_ne_top _ _)

end OAI.NumberTheory.Langlands.Profile
