module

public import OAI.NumberTheory.Langlands.LMS.Rail.RailGeo
public import OAI.NumberTheory.Langlands.EN.PixelAmbient.PixelsAmbient
public import OAI.NumberTheory.Langlands.LMS.Sections.Line.SectionLine
public import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Rel.Slide
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Evaluating entropy geometry along rails

Rail-compatible sections give almost everywhere release of states;
good sections give continuous release.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Rail

open EN MeasureTheory Filter

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
    {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
    (s : Sections S μ L) {F : SGFun K.groupoid (Row.core C)}
    {c : ∀ A, ℝ → S (F.row A)} {d : ∀ i A, ℝ → L i (F.row A)}
    (h : S.Rail F c) (k : ∀ i, (L i).Rail F (d i))

structure Guard (_ : S.Rail F c) (_ : ∀ i, (L i).Rail F (d i)) : Prop where
  line (A) : s.Line (c A) (fun i => d i A)
  speed (i A) : dist (d i A 1) 0 = dist (c A 1) 0
  segment {A} {x y : S A} : s.Good x → s.Good y → ∀ t,
    s.Good (interp x y t) ∧ ∀ i, s.rep (interp x y t) i = interp (s.rep x i) (s.rep y i) t

namespace Guard

variable {s h k} (g : Guard s h k)
    [CenterAPI.{0}] {A B : Lab K}

def image (_ : Guard s h k) (x : State h.geo A) (i) : State (k i).geo A :=
  (k i).extract (s.rep (h.stamp x) i)

def Smooth (_ : Guard s h k) (x : State h.geo A) : Prop :=
  s.Good (h.stamp x)

theorem smooth_warm [CompactSpace Ω] {x : State h.geo A} (hx : g.Smooth x) (t) :
    g.Smooth (warm x t) := by
  rw [Smooth,h.stamp_warm]
  exact (g.line A).good_slide g.segment hx t

theorem smooth_interp {x y : State h.geo A} (hx : g.Smooth x) (hy : g.Smooth y) (t) :
    g.Smooth (interp x y t) := by
  rw [Smooth,h.stamp.map_interp]; exact (g.segment hx hy t).1

theorem smooth_push (e : Lab.Gate A B) {x} (hx : g.Smooth x) :
    g.Smooth (EN.push e x) := by
  rw [Smooth,h.stamp.map_push]; exact Sections.Good.act hx _

theorem smooth_tens {x : State h.geo A} {y : State h.geo B}
    (hx : g.Smooth x) (hy : g.Smooth y) : g.Smooth (x ⊗ₑ y) := by
  rw [Smooth,h.stamp.map_tens]; exact (Sections.Good.mul hx hy).act _

variable [∀ i, (L i).Pure]

theorem rel (x : State h.geo A) :
    s.Rel (h.stamp x) (fun i => (k i).stamp (g.image x i)) := by
  filter_upwards [(s.centered_iff _).mp (h.stamp.centered x),
    ((g.line A).parallel_iff _).mp (h.parallel_stamp x)] with i hi hp
  exact ((k i).stamp_extract _ (Pure.centered _ hi) hp).symm

theorem ae_image_eq {x : State h.geo A} {y : ∀ i, State (k i).geo A}
    (hy : s.Rel (h.stamp x) (fun i => (k i).stamp (y i))) :
    ∀ᵐ i ∂μ, g.image x i = y i :=
  (((g.rel x).eq_iff hy).mp rfl).mono fun i hi => ((k i).stamp.inj ..).mp hi

variable [CompactSpace Ω] [μ.IsOpenPosMeasure]

theorem stamp_image {x : State h.geo A} (hx : g.Smooth x) (i) :
    (k i).stamp (g.image x i) = s.rep (h.stamp x) i := by
  refine (k i).stamp_extract _ (Pure.centered _ ?_) ?_
  · exact closure_minimal (fun _ => id)
      (isClosed_eq (s.continuous_rk hx) continuous_const)
      (Measure.dense_of_ae ((s.centered_iff _).mp (h.stamp.centered x)) i)
  · exact (g.line A).parallel_rep g.segment hx (h.parallel_stamp x) i

def pixels : PixelAmbient h.geo μ (fun i => (k i).geo) where
  image := g.image
  rate_eq i := funext fun A => by rw [(k i).rate,h.rate,g.speed]
  image_zero A i := by
    rw [image,h.stamp.map_zero,s.rep_zero_exact,
      ← (k i).stamp.map_zero A,extract_stamp]
  integrable_dist_sq x y := (g.rel x).integrable_dist_sq (g.rel y)
  integral_dist_sq x y := (g.rel x).integral_dist_sq (g.rel y)
  ae_push e x := g.ae_image_eq ((g.rel x).act (F.iso e))
  ae_tens {A B} x y := g.ae_image_eq (((g.rel x).mul (g.rel y)).act (F.mulIso A B))
  ae_warm {A} x t := by
    apply g.ae_image_eq
    simp_rw [stamp_warm]
    have z := g.line A
    exact (g.rel x).slide z.integrated (.of_forall z.fiber) z.rel t
  ae_interp x y t := by
    apply g.ae_image_eq
    simp_rw [EN.Print.map_interp]
    exact (g.rel x).interp (g.rel y) t
  Smooth := g.Smooth
  smooth_push := g.smooth_push
  smooth_tens := g.smooth_tens
  continuous_dist hx hy := by
    replace hx : g.Smooth _ := hx
    replace hy : g.Smooth _ := hy
    simp_rw [← dist_stamp, g.stamp_image hx,g.stamp_image hy]
    exact s.continuous_dist hx hy
  image_push e _ hx i := by
    rw [← (k i).stamp.inj,g.stamp_image (g.smooth_push e hx),
      (k i).stamp.map_push,g.stamp_image hx]
    exact Sections.Good.rep_act hx (F.iso e) i
  image_tens hx hy i := by
    rw [← (k i).stamp.inj,g.stamp_image (g.smooth_tens hx hy),h.stamp.map_tens,
      (k i).stamp.map_tens,g.stamp_image hx,g.stamp_image hy,
      (Sections.Good.mul hx hy).rep_act,Sections.Good.rep_mul hx hy]
  image_warm {A _} hx t i := by
    rw [← (k i).stamp.inj,g.stamp_image (g.smooth_warm hx t),h.stamp_warm,
      (k i).stamp_warm,g.stamp_image hx]
    exact (g.line A).rep_slide g.segment hx t i
  image_interp hx hy t i := by
    rw [← (k i).stamp.inj,g.stamp_image (g.smooth_interp hx hy t),h.stamp.map_interp,
      (k i).stamp.map_interp,g.stamp_image hx,g.stamp_image hy]
    exact (g.segment hx hy t).2 i

omit [CompactSpace Ω] [μ.IsOpenPosMeasure] in
theorem of_rel (x : S (F.row A)) (f : ∀ i, State (k i).geo A)
    (hx : s.Rel x (fun i => (k i).stamp (f i))) :
    h.stamp (h.extract x) = x ∧ (∀ᵐ i ∂μ, g.image (h.extract x) i = f i) := by
  have hx' : h.stamp (h.extract x) = x := by
    apply h.stamp_extract
    · unfold Centered
      rw [← (hx.mul hx).integral_dist_sq (s.rel_zero _), ← hx.integral_dist_sq (s.rel_zero _),
        ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun i => (k i).stamp.centered (f i))
    · exact (hx.parallel_iff (g.line A).integrated
        (.of_forall (g.line A).fiber) (g.line A).rel).mpr
        (.of_forall fun i => (k i).parallel_stamp (f i))
  refine ⟨hx', g.ae_image_eq ?_⟩; rwa [hx']

theorem pastingOn (u : Set Ω) [DecidablePred (· ∈ u)]
    (hp : ∀ A (x y : S A), s.Represents (fun i => if i ∈ u then s.rep x i else s.rep y i)) :
    g.pixels.PastingOn u := by
  intro A x y
  obtain ⟨z,hz⟩ := hp _ (h.stamp x) (h.stamp y)
  let f i := if i ∈ u then g.image x i else g.image y i
  have hf : s.Rel z (fun i => (k i).stamp (f i)) := hz.congr (by
    filter_upwards [g.rel x,g.rel y] with i hx hy
    by_cases hi : i ∈ u <;> simp [hi,f,hx,hy])
  refine ⟨h.extract z, ?_⟩
  filter_upwards [(g.of_rel z f hf).2] with i hi
  rw [show g.pixels.image _ i = _ from hi]
  by_cases hu : i ∈ u <;> simp [hu,f] <;> rfl

end Guard
end OAI.NumberTheory.Langlands.LMS.Rail
