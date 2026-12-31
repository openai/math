module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Job
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Frames
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Admissible windows in a chain experiment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

/-- All masks used as probes for the chain estimates have support
in the log-band (negative log coordinates) from base to base+width.
We also keep track of angular restrictions. -/
structure Scoped (J : Job) (s : Set Angle) (f : Image) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∃ C, ∀ x, f x ≤ C
  radial {x} : f x ≠ 0 → radius x ∈ Icc J.bottom (4 * J.Q)
  angle {x} : f x ≠ 0 → x.1 ∈ s

variable {J : Job} {s t : Set Angle} {f g : Image}

lemma scoped_zero : Scoped J s 0 where
  meas := measurable_const
  nonneg _ := le_rfl
  bound := ⟨0,fun _ => le_rfl⟩
  radial h := False.elim (h rfl)
  angle h := False.elim (h rfl)

namespace Scoped

lemma van (h : Scoped J s f) {x} (hx : x.1 ∉ s) : f x = 0 :=
  not_ne_iff.mp (mt h.angle hx)

lemma mask (h : Scoped J s f) : Mask f (Icc J.base (J.base + J.width)) := by
  refine mask_of_memLp ⟨_,Subset.rfl⟩ ?_ (Filter.Eventually.of_forall h.nonneg) ?_
  · obtain ⟨C,hC⟩ := h.bound
    refine memLp_top_of_bound h.meas.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro x
    rw [Real.norm_of_nonneg (h.nonneg x)]
    exact hC x
  · refine Filter.Eventually.of_forall (fun x hx => ?_)
    obtain ⟨hl,hu⟩ := h.radial hx
    have hl' := Real.log_le_log J.bottom_pos hl
    have hu' := Real.log_le_log (radius_pos _) hu
    rw [radius,Real.log_exp] at hl' hu'
    unfold Job.width Job.base
    constructor <;> linarith

lemma mono (h : Scoped J s f) (hs : s ⊆ t) : Scoped J t f :=
  { h with angle := fun h' => hs (h.angle h') }

lemma add (h : Scoped J s f) (h' : Scoped J s g) : Scoped J s (f + g) where
  meas := h.meas.add h'.meas
  nonneg x := add_nonneg (h.nonneg x) (h'.nonneg x)
  bound := by
    obtain ⟨C,hC⟩ := h.bound; obtain ⟨D,hD⟩ := h'.bound
    exact ⟨C+D, fun x => add_le_add (hC x) (hD x)⟩
  radial {x} hx := by
    by_cases a : f x = 0
    · exact h'.radial (by simpa [a] using hx)
    exact h.radial a
  angle {x} hx := by
    by_cases a : f x = 0
    · exact h'.angle (by simpa [a] using hx)
    exact h.angle a

lemma smul (h : Scoped J s f) {c : ℝ} (hc : 0 ≤ c) : Scoped J s (c • f) where
  meas := measurable_const.mul h.meas
  nonneg x := mul_nonneg hc (h.nonneg x)
  bound := by
    obtain ⟨C,hC⟩ := h.bound
    exact ⟨c*C,fun x => mul_le_mul_of_nonneg_left (hC x) hc⟩
  radial hx := h.radial (fun hz => hx (by simp [hz]))
  angle hx := h.angle (fun hz => hx (by simp [hz]))

lemma smaller (h : Scoped J s f) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (hle : g ≤ f) :
    Scoped J s g where
  meas := hg
  nonneg := hn
  bound := h.bound.imp (fun _ h' x => (hle x).trans (h' x))
  radial {x} hx := h.radial (((hn x).lt_of_ne (Ne.symm hx)).trans_le (hle x)).ne'
  angle {x} hx := h.angle (((hn x).lt_of_ne (Ne.symm hx)).trans_le (hle x)).ne'

lemma cut (h : Scoped J s f) (ht : MeasurableSet t) :
    Scoped J t ((Prod.fst ⁻¹' t).indicator f) := by
  refine { h.smaller (h.meas.indicator (measurable_fst ht))
    (indicator_nonneg (fun x _ => h.nonneg x))
    (indicator_le_self' (fun x _ => h.nonneg x)) with angle := ?_ }
  intro x hx; contrapose! hx; exact indicator_of_notMem (show x ∉ Prod.fst ⁻¹' t from hx) _

end Scoped

/-- Flat temperature on a sector and negative-log band. -/
def rect (s : Set Angle) (I : Set ℝ) (c : ℝ) : Image :=
  (s ×ˢ I).indicator fun _ => c

lemma scoped_rect {I : Set ℝ} {c : ℝ}
    (hs : MeasurableSet s) (hi : MeasurableSet I) (hc : 0 ≤ c)
    (hr : ∀ y ∈ I, Real.exp (-y) ∈ Icc J.α J.Q) :
    Scoped J s (rect s I c) where
  meas := measurable_const.indicator (hs.prod hi)
  nonneg := indicator_nonneg (fun _ _ => hc)
  bound := ⟨c, fun x => indicator_le_self' (f := fun _ => c) (fun _ _ => hc) x⟩
  radial {x} hx :=
    have hm : x ∈ s ×ˢ I := by_contra fun hz => hx (indicator_of_notMem hz _)
    have hy := hr _ hm.2
    ⟨J.bottom_le.trans hy.1, hy.2.trans (by linarith [J.Qpos])⟩
  angle {x} hx :=
    have hm : x ∈ s ×ˢ I := by_contra fun hz => hx (indicator_of_notMem hz _)
    hm.1

namespace Job

variable (J)

def boxA (c : ℝ) : Image := rect J.anchor (J.band J.α) c
def boxB (c : ℝ) : Image := rect J.drive (J.band J.β) c
def initial : Image := J.boxA J.prior
def boost : Image := J.boxB J.b
def demand : Image := rect J.home J.target J.H

lemma boxA_scoped {c} (hc : 0 ≤ c) : Scoped J J.anchor (J.boxA c) :=
  scoped_rect J.anchor_sec.meas measurableSet_Ioo hc
    (fun _ => J.band_segment le_rfl J.αle)

lemma boxB_scoped {c} (hc : 0 ≤ c) : Scoped J J.drive (J.boxB c) :=
  scoped_rect J.drive_sec.meas measurableSet_Ioo hc
    (fun _ => J.band_segment J.αβ J.βle)

lemma initial_scoped : Scoped J J.anchor J.initial := J.boxA_scoped J.prior_nonneg
lemma boost_scoped : Scoped J J.drive J.boost := J.boxB_scoped J.bpos.le

lemma demand_scoped : Scoped J J.home J.demand :=
  scoped_rect J.home_sec.meas measurableSet_Ioo J.Hpos.le
    (fun _ h => J.band_segment J.αle le_rfl (J.target_band h))

end Job
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
