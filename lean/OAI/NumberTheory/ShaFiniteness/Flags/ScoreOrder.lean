module

public import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd
public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus

/-!
## Order comparisons by a joint score law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR.ScoreLaw
open MeasureTheory Filter Set

variable {X : Type*} [Flags X] {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (m : ScoreLaw S μ c) {x y : X}
include m

lemma ae_le (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y) : ∀ᵐ ω ∂μ, ω x ≤ ω y := by
  filter_upwards [m.ae_inf hx hy] with ω hω
  rw [inf_eq_left.mpr h] at hω
  exact hω.le.trans (min_le_right ..)

lemma le_of_ae (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x ≤ ω y) (hc : c ≠ 0 := by exact one_ne_zero) : x ≤ y := by
  refine le_iff_cut.mpr (fun t =>
    (m.seen_le_iff hs (hs.cut_mem hx t) (hs.cut_mem hy t) hc).mp ?_)
  refine (m.seen_cut hx t).le.trans (EventuallyLE.trans ?_ (m.seen_cut hy t).ge)
  exact h.mono (fun _ hxy ht => le_trans ht hxy)

lemma eq_of_ae (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x = ω y) (hc : c ≠ 0 := by exact one_ne_zero) : x = y :=
  le_antisymm (m.le_of_ae hs hx hy (h.mono fun _ => Eq.le) hc)
    (m.le_of_ae hs hy hx (h.mono fun _ => Eq.ge) hc)

lemma ae_cap (hs : MaxFlat S) (hx : x ∈ S) {a b : ℝ} (h : InCap a b x) :
    ∀ᵐ ω ∂μ, ω x ∈ Icc a b := by
  filter_upwards [m.ae_le (hs.anchor_mem a) hx h.1, m.ae_le hx (hs.anchor_mem b) h.2,
    m.ae_anchor a, m.ae_anchor b] with ω ha hb ea eb
  exact ⟨ea.ge.trans ha, hb.trans eb.le⟩

lemma ae_ind_cut (hs : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ∀ᵐ ω ∂μ, ω (ind (cut x t)) = if t ≤ ω x then 1 else 0 := by
  filter_upwards [m.ae_ind (hs.cut_mem hx t), m.seen_cut hx t] with ω h hω
  have hi : ω (ind (cut x t)) = 1 ↔ t ≤ ω x := iff_of_eq hω
  split
  · exact hi.mpr ‹_›
  · exact h.resolve_right (mt hi.mp ‹_›)

lemma int_two (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) (cx : Capped x) (cy : Capped y)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) :
    Integrable (fun ω => f (ω x) (ω y)) μ := by
  obtain ⟨a,b,h⟩ := cx
  obtain ⟨a',b',h'⟩ := cy
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod
    (isCompact_Icc (a := a') (b := b'))).exists_bound_of_continuousOn hf.continuousOn
  have := m.finite
  refine (integrable_const C).mono' ?_ ?_
  · have hm : Measurable (fun ω : X → ℝ => (ω x, ω y)) := by fun_prop
    exact (hf.measurable.comp hm).aestronglyMeasurable
  · filter_upwards [m.ae_cap hs hx h, m.ae_cap hs hy h'] with ω hx hy
    exact hC (ω x, ω y) ⟨hx,hy⟩

lemma int_one (hs : MaxFlat S) (hx : x ∈ S) (cx : Capped x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (ω x)) μ :=
  m.int_two hs hx hx cx cx (f := fun s _ => f s) (hf.comp continuous_fst)

end OAI.NumberTheory.HeckeWeil.AR.ScoreLaw
