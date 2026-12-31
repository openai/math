module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Duet
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Choice

/-!
# Gallery, static weather

Enlarge with a probe color able to service the chosen velocity (arbitrarily
small jump bands), and get compact width/fee domains.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open Filter
open scoped _root_.Topology

namespace ClockData

variable {Leg : Type} [Fintype Leg]
  {c : ClockData Leg} {p : ℕ} {l : List Leg} {w : c.Panel → ℝ}

def FitsBelow (p : ℕ) (l : List Leg) (v b : Leg → ℝ) : Prop :=
  (l.Pairwise fun i i' ↦ b i' < v i) ∧ (∀ i i', b i' < p * v i)

omit [Fintype Leg] in
private lemma Native.fits (hw : c.Native p l w) :
    FitsBelow p l (fun i ↦ w (.inl i)) (fun i ↦ w (.inl i)) :=
  ⟨hw.pairwise, hw.ratio⟩

private lemma FitsBelow.ev {v b : Leg → ℝ} (h : FitsBelow p l v b) :
    ∀ᶠ x in 𝓝 (v, b), FitsBelow p l x.1 x.2 := by
  simp only [FitsBelow, List.pairwise_iff_get, eventually_and, eventually_all]
  constructor
  · intro i j hij
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
      (List.pairwise_iff_get.mp h.1 i j hij)
  · intro i j
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (h.2 i j)

/-- Open-margin criterion on leg speeds only (independent of knob). -/
def Playroom (p : ℕ) (l : List Leg) (v : Leg → ℝ) (δ : ℝ) : Prop :=
  FitsBelow p l v fun i ↦ v i * Real.exp δ

lemma Native.playroom (hw : c.Native p l w) :
    ∀ᶠ x in 𝓝 ((fun i ↦ w (.inl i)), (0:ℝ)), Playroom p l x.1 x.2 := by
  have h : Continuous fun x : (Leg → ℝ) × ℝ ↦ (x.1, fun i ↦ x.1 i * Real.exp x.2) := by
    fun_prop
  exact h.continuousAt.eventually (FitsBelow.ev (by simpa using hw.fits))

lemma playroom_of_compact {K : Set (c.Panel → ℝ)} (h : IsCompact K)
    (hw : ∀ v ∈ K, c.Native p l v) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ v ∈ K, Playroom p l (fun i ↦ v (.inl i)) δ := by
  apply h.eventually_forall_of_forall_eventually
  intro v hv
  have g : Continuous fun y : ℝ × (c.Panel → ℝ) ↦ ((fun i ↦ y.2 (.inl i)), y.1) := by
    fun_prop
  exact (g.tendsto (0, v)).eventually (hw v hv).playroom

omit [Fintype Leg] in
/-- Given native speed(s), one can set the hardware knob of the
station small enough that **every** hub can serve. -/
lemma Native.spans (hw : c.Native p l w)
    (room : Playroom p l (fun i ↦ w (.inl i)) c.knob.val) (u : c.Color) :
    c.Spans p l u w := by
  have reach (i) : c.reach u w i < w i * Real.exp c.knob.val :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (c.extraTime_diff_lt_knob u i)) (hw.pos _)
  exact ⟨hw, room.1.imp (fun h ↦ (reach _).trans h), fun i j ↦ (reach _).trans (room.2 i j)⟩

lemma Native.eventually_spans_of_eq (hw : c.Native p l w) {u : c.Color}
    (Z : ∀ i : Leg, c.reach u w (.inl i) = w (.inl i)) :
    ∀ᶠ t in 𝓝 u, c.Spans p l t w := by
  let f (t : c.Color) := ((fun i ↦ w (.inl i)), fun i ↦ c.reach t w (.inl i))
  have cts : Continuous f := continuous_const.prodMk (continuous_pi (fun _ ↦
    continuous_const.mul (((c.continuous_extraTime ..).sub (c.continuous_extraTime ..)).rexp)))
  have h : FitsBelow p l (f u).1 (f u).2 := by simpa only [f, Z] using hw.fits
  filter_upwards [(cts.tendsto u).eventually h.ev] with _ e
  exact ⟨hw, e.1, e.2⟩

lemma Native.eventually_spans (hw : c.Native p l w) :
    ∀ᶠ t in 𝓝 (0 : c.Color), c.Spans p l t w := by
  have E (i : Leg) (b) : c.extraTime 0 (.inl i) b = 0 := by
    simp [extraTime, extraGap, lower, upper, time, onset, c.knob.property.le]
  have Z (i : Leg) : c.reach 0 w (.inl i) = w (.inl i) := by simp [reach, E]
  exact hw.eventually_spans_of_eq Z

end ClockData

namespace Slam

open Filigree Moray Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

variable {g : Rise l Unit}
  {w : S.clock.Panel → ℝ} {ι : Type} [Fintype ι] {cols : ι → S.clock.Color}

structure Swift (s : Slate S) (a : S.QuakeShape) (p : ℕ) (w : S.clock.Panel → ℝ) : Prop where
  spans : S.clock.Spans p (a.order false) s.z w
  rat : S.clock.RatLen s.z

/-- Solver, also requesting suitability of hub for listed speed(s). -/
theorem polish_swift_nhds {a : S.QuakeShape} {q : ℕ} (hq : 1 < q) (cols : ι → S.clock.Color)
    {U : Set S.clock.Color} (op : IsOpen U) (hu : 0 ∈ U)
    (cu : ∀ i, cols i ∈ U)
    (hc : ∀ i, cols i ∈ dyes a q) {D : Type*} [Finite D] (p : D → ℕ)
    (w : D → S.clock.Panel → ℝ) (hw : ∀ d, S.clock.Native (p d) (a.order false) (w d)) :
    ∃ s, Polished s a q ∧ Records s cols ∧ (∀ i, s.X i ∈ U) ∧
      ∀ d, Swift s a (p d) (w d) := by
  obtain ⟨z, ⟨⟨hue, rat⟩, zu⟩, sp⟩ := (((frequently_dyes (a := a) hq).and_eventually
    (show ∀ᶠ z in 𝓝 0, z ∈ U from op.mem_nhds hu)).and_eventually
      (eventually_all.mpr fun d ↦ (hw d).eventually_spans)).exists
  obtain ⟨s, h, r, rfl, hX⟩ := polish_at hq cols (op.inter isOpen_dyes) Set.inter_subset_right
    (fun i ↦ ⟨cu i, hc i⟩) ⟨zu, hue⟩
  exact ⟨s, h, r, fun i ↦ (hX i).1, fun d ↦ ⟨sp d, rat⟩⟩

/-- Solver, also requesting suitability of hub for listed speed(s). -/
theorem polish_swift {a : S.QuakeShape} {q : ℕ} (hq : 1 < q) (cols : ι → S.clock.Color)
    (hc : ∀ i, cols i ∈ dyes a q) {D : Type*} [Finite D] (p : D → ℕ)
    (w : D → S.clock.Panel → ℝ) (hw : ∀ d, S.clock.Native (p d) (a.order false) (w d)) :
    ∃ s, Polished s a q ∧ Records s cols ∧ ∀ d, Swift s a (p d) (w d) := by
  obtain ⟨s, h, r, -, sp⟩ := polish_swift_nhds hq cols isOpen_univ trivial
    (fun _ ↦ trivial) hc p w hw
  exact ⟨s, h, r, sp⟩

open Clearance ArithmeticShtukas.Latitude

lemma venue_fee {f : Face} {fc : Col → S.clock.Color}
    (hc : ∀ i ∈ f, fc i ∈ hues g) (pos : ∀ i, 0 < w i) :
    ∃ D : Domain S.clock, D.Good ∧ D.Strict p ((g.y ()).order false) ∧ Mild D f fc ∧
      ∀ i, D.σ < w i := by
  obtain ⟨K, k, b, s, h⟩ := choice_K (z := fun i : f ↦ fc i)
    (fun i ↦ (hc i i.property).1.basic)
    (fun i ↦ isOpen_dyes.mem_nhds (hc i i.property))
  have lo : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ i, σ < w i :=
    (eventually_all.mpr fun i ↦ gt_mem_nhds (pos i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨σ, gd, mi, low⟩ := ((choice_good k b).and
    ((choice_mild (fun i hi ↦ h ⟨i, hi⟩)).and lo)).exists
  exact ⟨_, gd, fun i hi ↦ s hi, mi, low⟩

end Slam

end OAI.NumberTheory.Langlands.LatticeModifications
