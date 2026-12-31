module

public import OAI.NumberTheory.Langlands.LocalMarks
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.HomePricing

import OAI.NumberTheory.Langlands.IsGeoLine.LineMeter
import OAI.NumberTheory.Langlands.CAT0Line

/-!
# Rotor slit

An interval reading against a line of probe points. As a generic
projector it integrates on any parallel lines with the same slope bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open EN _root_.Filter

private lemma end_eq {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {f g : ℝ → X} (hf : IsGeoLine f) (hg : IsGeoLine g)
    {M : ℝ} (h : ∀ t, dist (f t) (g t) ≤ M) :
    titsEnd f = titsEnd g := by
  refine Tits.unique (f 0) fun t ht => ?_
  rw [hf.ray.titsEnd_ray ht]
  refine hf.ray.asymptotic_bounded _ (g 0) M ?_ ht
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [hg.ray.titsEnd_ray hs]
  exact h _

variable {K : LabelKit} {A : Lab K} {G : Geo K}

/-- Axis with a slit. -/
structure Slit (G : Geo K) (A : Lab K) where
  line : ℝ → State G A
  geo : IsGeoLine line
  lo : ℝ
  hi : ℝ

namespace Slit

/-- Parallel line through y, reaching z at time t. -/
def Step (s : Slit G A) (y z : State G A) (t : ℝ) :=
  ∃ g, IsGeoLine g ∧ g 0 = y ∧ g t = z ∧ ∃ d, ∀ r, dist (g r) (s.line r) ≤ d

lemma axis (s : Slit G A) (t : ℝ) : s.Step (s.line 0) (s.line t) t :=
  ⟨_,s.geo,rfl,rfl,0,by simp⟩

def Lit (s : Slit G A) (y : State G A) := s.Step y y 0

variable {t : ℝ}

lemma Step.left {s : Slit G A} {y z} (h : s.Step y z t) : s.Lit y :=
  let ⟨_,h,e,_,d⟩ := h; ⟨_,h,e,e,d⟩

lemma Step.rev {s : Slit G A} {y z} (h : s.Step y z t) : s.Step z y (-t) := by
  obtain ⟨g,h,rfl,rfl,M,k⟩ := h
  refine ⟨_,h.shift t,by rw [add_zero],by rw [add_neg_cancel], |t| * dist (g 1) (g 0) + M, fun r => ?_⟩
  refine (dist_triangle ..).trans (add_le_add ?_ (k r))
  rw [h,add_sub_cancel_right]

end Slit


variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {F : RateAtlas K} {p : Nat.Primes}
  [BT.AptAPI.{0}] {q : Vocalist F p C}

abbrev Clerk (q : Vocalist F p C) (A : Lab K) := Mor (q.rep.fiber.wire A) (q.rep.fiber.wire A)

/-- Integrates from z to y if paying c. -/
abbrev Fees (q : Vocalist F p C) (f : Clerk q A) (y z : State q.geo A) (c : ℝ) :=
  CForm.Integral (shift (q.vocal.draw z) (-c)).val (q.vocal.draw y).val f

abbrev Safe (q : Vocalist F p C) (f : Clerk q A) (y : State q.geo A) :=
  CForm.Integral (q.vocal.draw y).val (q.vocal.draw y).val f

omit [VelocityKit] [BT.AptAPI] in
lemma draw_geo (hq : q.Valid) {f : ℝ → State q.geo A} (hf : IsGeoLine f) :
    IsGeoLine (fun t => q.vocal.draw (f t)) := by
  intro s t
  rw [(hq.vocal.isometry _).dist_eq,(hq.vocal.isometry _).dist_eq,hf]

namespace Slit

open Geometry.Langlands

variable (hq : q.Valid)

def meter (s : Slit q.geo A) : Meter (Sb (q.rep.fiber.wire A)) ℝ :=
  letI : Nonempty (Meter (Sb (q.rep.fiber.wire A)) ℝ) := ⟨.const _ 0⟩
  Classical.epsilon fun m => m.Marks (fun t => q.vocal.draw (s.line t))

def clerk (s : Slit q.geo A) : Clerk q A := s.meter.proj (Set.Icc s.lo s.hi)

include hq

omit [BT.AptAPI] in
lemma marks (s : Slit q.geo A) :
    s.meter.Marks (fun t => q.vocal.draw (s.line t)) :=
  Classical.epsilon_spec (draw_geo hq s.geo).exists_marks

attribute [local instance] BT.Flat.cat

lemma marks_also (s : Slit q.geo A) {g : ℝ → State q.geo A}
    (hg : IsGeoLine g) {M : ℝ} (h : ∀ t, dist (g t) (s.line t) ≤ M) :
    s.meter.Marks (fun t => q.vocal.draw (g t)) := by
  have m := s.marks hq
  have h' (t) : dist (q.vocal.draw (g t)) (q.vocal.draw (s.line t)) ≤ M := by
    rw [(hq.vocal.isometry _).dist_eq]
    exact h _
  refine ⟨draw_geo hq hg,?_,?_⟩
  · rw [end_eq (draw_geo hq hg) m.line h',m.pos]
  rw [titsBack,end_eq (draw_geo hq hg).rev m.line.rev (fun t => h' (-t))]
  exact m.neg

variable {s : Slit q.geo A} {y z : State q.geo A} {t c : ℝ}

lemma Step.arbitrary (h : s.Step y z t) {I : Set ℝ} (hI : MeasurableSet I)
    (hc : ∀ r ∈ I, t * r ≤ c) :
    Fees q (s.meter.proj I) y z c := by
  obtain ⟨g,hg,rfl,rfl,d,k⟩ := h
  obtain ⟨X,hx⟩ := hq.realized (g 0)
  obtain ⟨Y,hy⟩ := hq.realized (g t)
  have m := s.marks_also hq hg k
  rw [Fees, ← CForm.integral_eshift c, ← EBT.Cell.val_shift,
    shift_shift,neg_add_cancel,shift_zero, ← hx, ← hy, Finish.eshift_mk,
    CForm.integral_mk]
  exact m.from_slide (m.line.parallel 0) hx.symm
    (by rw [m.line.slide_line, zero_add]; exact hy.symm)
    hI (Eventually.of_forall hc)

lemma Step.fees (h : s.Step y z t)
    (hc : ∀ r ∈ Set.Icc s.lo s.hi, t * r ≤ c) :
    Fees q s.clerk y z c :=
  h.arbitrary hq measurableSet_Icc hc

lemma Lit.arbitrary (h : s.Lit y) {I : Set ℝ} (hI : MeasurableSet I) :
    Safe q (s.meter.proj I) y := by
  have := Step.arbitrary hq h (c:=0) hI (by simp)
  rw [Fees,neg_zero,shift_zero] at this
  exact this

lemma Lit.safe (h : s.Lit y) : Safe q s.clerk y :=
  h.arbitrary hq measurableSet_Icc

end Slit

/-- Composite slits. -/
def Rotor (G : Geo K) (A : Lab K) := List (Slit G A)

namespace Rotor

instance : Membership (Slit G A) (Rotor G A) :=
  inferInstanceAs (Membership _ (List _))

def Lit (r : Rotor G A) (y : State G A) :=
  ∀ s ∈ r, s.Lit y

def clerk (r : Rotor q.geo A) : Clerk q A :=
  List.foldr (fun s f => s.clerk ≫ₐ f) (aid _) r

def length (r : Rotor G A) : ℕ := List.length r

variable {r : Rotor q.geo A} {y z : State q.geo A}

theorem safe (hq : q.Valid) (h : r.Lit y) : Safe q r.clerk y := by
  induction r with
  | nil => exact (CForm.integral_aid ..).mpr le_rfl
  | cons s r ih =>
      exact ((h _ List.mem_cons_self).safe hq).seq (ih fun _ k => h _ (List.mem_cons_of_mem _ k))

theorem fees (hq : q.Valid) (hy : r.Lit y) (hz : r.Lit z) {s : Slit q.geo A}
    (hs : s ∈ r) {t c : ℝ} (h : s.Step y z t)
    (hc : ∀ u ∈ Set.Icc s.lo s.hi, t * u ≤ c) :
    Fees q r.clerk y z c := by
  induction r with
  | nil => cases hs
  | cons d r ih =>
      have ky : Lit r y := fun _ k => hy _ (List.mem_cons_of_mem _ k)
      have kz : Lit r z := fun _ k => hz _ (List.mem_cons_of_mem _ k)
      rcases List.mem_cons.mp hs with rfl|hs
      · exact (h.fees hq hc).seq (safe hq ky)
      exact ((CForm.integral_eshift (-c)).mpr
        ((hz d List.mem_cons_self).safe hq)).seq (ih ky kz hs)

end Rotor
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
