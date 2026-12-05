module

public import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Surgery.Drilling.AnnulusCoordinates
public import OAI.Yamabe.Surgery.Drilling.Reference
public import OAI.Yamabe.Surgery.Drilling.FlatAnnulus

namespace OAI

/-! # TaperedCorner for the holonomy corridor -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter Topology
open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

open TorusCap Set Real

venue X E4

abbrev Cyl := ℝ × Tor3
abbrev cyl : Cyl → AmbientCapPoint := DiskBundle.markedPolar .old

lemma norm_cyl {z : Cyl} (hz : 0 < z.1) : ‖(cyl z).1‖ = z.1 :=
  (DiskBundle.radius_markedPolar .old z).trans (abs_of_pos hz)

/-- Context for all estimates; b₀ pure reference, b actual base. -/
structure TaperedCorner (X : Type) [TopologicalSpace X] [Space X] [Model X E4] where
  P : CornerProfile
  δ : ℝ
  R : ℝ
  raw : AmbientCapPoint → X
  o : Orientation X
  b₀ : HybridGeometry X
  b : HybridGeometry X
  act : ℝ
  cornerChart : ℝ
  doubleChart : DoubleCornerChart δ raw
  reference : P.LocalModel δ R raw o b₀
  aug : Augmented (capped (k R) raw) act cornerChart (Taper.solder R cornerChart) b₀ b
  C : ℝ
  Cm : ℝ
  CM : ℝ
  profile : ProfileBound P C
  mer (r : ℝ) : r ∈ Icc 0 10 → r ≤ Cm * (Taper.profile R cornerChart r).mer
  frame (r : ℝ) : ‖(Taper.profile R cornerChart r).frame‖^2 ≤ CM * (Taper.profile R cornerChart r).frame.det
  large : ScaleConditions δ C Cm CM R

namespace TaperedCorner

variable (s : TaperedCorner X)

def cap : AmbientCapPoint → X := capped (k s.R) s.raw

/-- Corridor annulus. -/
def ann : Cyl → X := s.cap ∘ cyl

def taper : Solder AmbientCapPoint E4 := Taper.solder s.R s.cornerChart

/-- Inner coframe given by rotating pulled taper coframe. -/
def near : Solder Cyl E4 :=
  (s.taper.pull cyl).rotate (fun z => rot01SO (-z.2 1))

/-- Pointwise single-valued prescription from the reference coframe,
independent of the half-angle. -/
def Far (z : Cyl) (S : Response) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ w^2 = wave (z.2 0) ∧ AlmostKahlerBlock s.P s.R z.1 w S

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma Far.unique {z : Cyl} {S S' : Response} (h : s.Far z S) (h' : s.Far z S') : S = S' := by
  obtain ⟨_, _, hw, h⟩ := h
  obtain ⟨_, _, hw', h'⟩ := h'
  exact h.unique (h'.change (hw.trans hw'.symm))

/-- Corridor periodic coframe. -/
def tau : Solder Cyl E4 :=
  fun z => if z.1 < 10 then s.near z else Classical.epsilon (s.Far z)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma tau_near {z : Cyl} (hz : z.1 < 10) : s.tau z = s.near z := ite_eq_left hz

/-- Combined validity of the coframe as representing the actual
metric and orientation. -/
structure Frame (z : Cyl) : Prop where
  good : s.tau.RegularAt 1 ⊤ z
  metric : s.b.g.pull s.ann z = s.tau.metric z
  orient : s.o.pull s.ann z = s.tau.orient z

/-- Working zone for cap fit. -/
def radius : ℝ := s.δ / k s.R

structure Fits (z : Cyl) : Prop where
  pos : 0 < z.1
  small : z.1 < s.radius

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

lemma radius_iff {r : ℝ} : r < s.radius ↔ k s.R * r < s.δ :=
  lt_div_iff₀' (k_pos _)

lemma reach_fits : reach s.R < s.radius :=
  s.radius_iff.mpr s.large.inside

lemma ten_fits : 10 < s.radius :=
  lt_trans (by linarith [s.large.reaches] : 10 < reach s.R) s.reach_fits

lemma cap_cornerChart : CornerChart s.radius s.cap :=
  s.doubleChart.capped (k_pos s.R) (div_pos s.doubleChart.pos (k_pos _))
    (mul_div_cancel₀ _ (k_pos _).ne').le

end

variable {s} {z : Cyl}

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

lemma Fits.eventually (h : s.Fits z) : ∀ᶠ w in 𝓝 z, s.Fits w :=
  (continuous_fst.continuousAt.eventually (Ioo_mem_nhds h.pos h.small)).mono
    fun _ hw => ⟨hw.1, hw.2⟩

lemma Fits.cyl_in (h : s.Fits z) : ‖(cyl z).1‖ < s.radius := by
  rw [norm_cyl h.pos]
  exact h.small

lemma Fits.cap_localDiffeomorphismAt (h : s.Fits z) : LocalDiffeomorphismAt ⊤ s.cap (cyl z) :=
  s.cap_cornerChart.la _ h.cyl_in

lemma Fits.outside (h : s.Fits z) {r : ℝ} (hr : r ≤ z.1) :
    s.ann z ∉ s.cap '' {w : AmbientCapPoint | ‖w.1‖ < r} := by
  rintro ⟨w, hw, eq⟩
  have hw' : ‖w.1‖ < z.1 := lt_of_lt_of_le hw hr
  have e := s.cap_cornerChart.inj (hw'.trans h.small) h.cyl_in eq
  rw [e, norm_cyl h.pos] at hw'
  exact lt_irrefl _ hw'

lemma Fits.full (h : s.Fits z) (hz : 8 < z.1) : s.b.σ (s.ann z) = 1 :=
  s.aug.outside _ (h.outside hz.le)

lemma Fits.same (h : s.Fits z) (hz : 8 < z.1) :
    s.b.g.pull s.ann =ᶠ[𝓝 z] s.b₀.g.pull s.ann := by
  filter_upwards [h.eventually, continuous_fst.continuousAt.eventually (lt_mem_nhds hz)]
    with w hw ho
  have he := s.aug.same _ (hw.outside (le_trans (by norm_num : (6:ℝ) ≤ 8) (le_of_lt ho)))
  change (s.b.g (s.ann w)).pull _ = _
  rw [he]
  rfl

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma Fits.presents (h : s.Fits z) (hz : 8 < z.1) {v : Cyl → AmbientCapPoint} (hv : Lift cyl v z) :
    TwistedAlmostKahler.Presents (s.o.pull s.ann) (s.b.g.pull s.ann) (TwistedAlmostKahler.mpull s.ann s.b.kahlerData)
      ((s.P.wedge s.R).pull (back s.R v)) (pullForm (back s.R v) CornerProfile.alpha) z := by
  rw [s.aug.ak]
  exact (hv.presents s.reference s.doubleChart (s.radius_iff.mp h.cyl_in)).congr
    .rfl (h.same hz) .rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma taper_flat {z : Cyl} (hz : 0 < z.1) (h : 0 < s.b.σ (s.ann z)) :
    Taper.profile s.R s.cornerChart z.1 = Taper.flatProfile s.R z.1 := by
  apply Taper.profile_start s.large.one
  rcases le_total 6 z.1 with h6|h6
  · exact .inr h6
  left
  rcases s.aug.ready with ha|ht
  · have hz7 : ‖(cyl z).1‖ ≤ 7 := by rw [norm_cyl hz]; linarith
    have eq : s.b.σ (s.ann z) = 1 - s.act := s.aug.inside _ hz7
    rw [eq, ha, sub_self] at h
    exact (lt_irrefl _ h).elim
  exact ht

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma taper_orient {w : AmbientCapPoint} (hw : ‖w.1‖ < 10) : s.o.pull s.cap w = s.taper.orient w :=
  (s.reference.capped_flat s.doubleChart s.large.one (s.radius_iff.mp s.ten_fits).le w hw).2.trans
    (Taper.solder_orientation ..).symm

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma taper_metric {w : AmbientCapPoint} (hw : ‖w.1‖ < 10) : s.b.g.pull s.cap w = s.taper.metric w :=
  s.aug.pull w hw

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma taper_good (w : AmbientCapPoint) : s.taper.RegularAt 1 ⊤ w :=
  Taper.solder_good s.large.one _ w

end TaperedCorner
end Yamabe.Surgery.Drilling.HolonomyTransfer

end

end OAI
