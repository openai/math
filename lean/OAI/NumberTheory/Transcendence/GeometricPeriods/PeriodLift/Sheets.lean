module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.TwoSheetReturns
public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.CompatibleSystems


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodLift

open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems Filter Matrix _root_.Topology

/-- *Grothendieck–André and Mumford–Tate* two sheets. The point x is at the anchor. -/
structure Track (W : Hall) where
  ι : Type
  σ : Type
  [fintype : Fintype ι]
  [fintype' : Fintype σ]
  g : ι → W.A
  idx : σ → ι
  c : ℕ → Couple W g idx
  s : Stage
  γ : ℝ
  α : ℝ
  trail : Trail c s γ α

attribute [instance] Track.fintype Track.fintype'

variable {W : Hall} {n : Type} [DecidableEq n] [Fintype n]

section
variable {Z : Hall}

/-- Generic MT group along pullback (iSup convention as in `Folio.mt`). -/
def along (X : Folio W n) (f : Pass Z W) : Subgroup (GL n ℂ) :=
  ⨆ z, (X.fiber (f.lift z)).mt

lemma along_le (X : Folio W n) (f : Pass Z W) : along X f ≤ X.mt :=
  iSup_le fun _ => X.fiber_le_mt _

lemma fiber_le_along (X : Folio W n) (f : Pass Z W) (z) :
    (X.fiber (f.lift z)).mt ≤ along X f :=
  le_iSup (fun t => (X.fiber (f.lift t)).mt) z

lemma along_here (X : Folio W n) (f : GeometricPeriods.Course Z W) :
    along X f.here = (X.pull f).mt := by
  simp_rw [along, Folio.mt, Folio.pull_fiber]

lemma along_comp (X : Folio W n) (f : GeometricPeriods.Course Z W) {Z' : Hall} (p : Pass Z' Z) :
    along X (f.here.comp p) = along (X.pull f) p := by
  simp_rw [along, Pass.comp_lift, ContinuousMap.comp_apply, Folio.pull_fiber]

end

namespace Track

variable (D : Track W)

/-- Scales k indexed by t. -/
abbrev k : ℕ → ℝ := D.s.k

abbrev pair (t : ℕ) : Pair W D.σ := (D.c t).toPair

abbrev Z (t : ℕ) : Hall := (D.c t).Z

abbrev pass (t : ℕ) : Pass (D.Z t) W := (D.c t).pass

/-- MT on the geometric component. -/
def H (X : Folio W n) (t : ℕ) : Subgroup (GL n ℂ) :=
  along X (D.pass t)

lemma H_le (X : Folio W n) (t : ℕ) : D.H X t ≤ X.mt := along_le ..

lemma fiber_le (X : Folio W n) (t) (z) :
    (X.fiber ((D.pass t).lift z)).mt ≤ D.H X t := fiber_le_along ..

abbrev fine (t : ℕ) : Port (D.Z t) D.σ := (D.c t).link.fine

def point (t : ℕ) (u : D.σ → ℂ) : W.Mark :=
  (D.pass t).lift ((D.fine t).mark u)

/-- The fine sheet. -/
def S (t : ℕ) : Set W.Mark := D.point t '' (D.fine t).disk

lemma S_nonempty (t : ℕ) : (D.S t).Nonempty :=
  ⟨_, _, Metric.mem_ball_self (D.fine t).pos, rfl⟩

/-- Compute selected coordinates at a mark. -/
def read (b : W.Mark) : D.σ → ℂ := W.loc b ∘ D.g ∘ D.idx

/-- Full coordinate tuple at the anchor. -/
def start : D.ι → ℂ := W.a ∘ D.g

def error (b : W.Mark) : ℝ := ‖W.loc b ∘ D.g - D.start‖

/-- Lift through spreading. -/
structure Follows {J : Hall} (w : Widen J W) (p : ℕ → Pair J D.σ) : Prop where
  closing : Pair.Closing p
  lift : ∀ᶠ t in atTop, (p t).LiftOf w (D.pair t)
  degree : D.s.Little (fun t => ((p t).degree : ℝ))

end Track

end OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodLift
