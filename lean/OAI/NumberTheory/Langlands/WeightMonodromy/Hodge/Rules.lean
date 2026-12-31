module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Clash
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Place
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Stage.Depth
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.Tower.TiltFn
public import OAI.NumberTheory.Langlands.Witt.Bounded

/-!
# Rules of the local experiments

Here we instantiate the abstract rules of Hodge clashes.
Offers: a trial and an analytic coefficient family (indexed also
by absolute slot labels). Tested at both ends of the trial.

Unlike the period argument we only use degree-zero ends.
Tiny means negligible at the scaled endpoint widths in the tests
of analytic transfer. Short means shallow enough at center to provide a unit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open ArithmeticGeometry.Langlands

open Adic

variable {p : ℕ} [Fact p.Prime]

/-- Analytic row blocks on each potential slot label. -/
structure Offer (d : Drift p) (B : Blocks p) (Z : Type) where
  y : d.T.X → AbsGal ℚ → Matrix B.U B.Y (AinfC p)
  z : d.T.X → AbsGal ℚ → Matrix B.U Z (AinfC p)
  analyticY (h i j) : d.T.AinfFn (fun x => y x h i j)
  analyticZ (h i j) : d.T.AinfFn (fun x => z x h i j)

/-- Offer as reply with a given Galois translate at a point. -/
def Offer.atPoint {d : Drift p} {B : Blocks p} {Z : Type} (o : Offer d B Z)
    (x : d.T.X) (g : Gp p) : Reply (AinfC p) B Z where
  g := (localPlace p).galMap g
  y := o.y x
  z := o.z x

/-- The Gauss norm (single coefficient). -/
abbrev chipGauss (r : ℝ) (z : AinfC p) : ℝ :=
  Witt.Bounded.gauss r (Witt.Bounded.of (Witt.Laurent.of z))

def Stage.cutoff (s : Stage) (p : ℕ) : Side → ℕ
  | .terminal => s.terminal p
  | .center => s.center

variable (p) in
/-- Trial rules for W/E. -/
def trialRules : Rules p (AinfC p) where
  ι := algebraMap _ _
  tiny s _ side z := chipGauss (s.cutoff p side : ℝ)⁻¹ z ≤ pRad p (s.b + 1)
  short s ε z := pRad p (ε * s.b) ≤ chipGauss 1 z
  can {B Z} s t c :=
    ∃ (d : Drift p) (e : d.Trial) (o : Offer d B Z),
      e.denom = s.denom p ∧ (s.contact : ℝ) ≤ e.contact ∧ e.dc = 0 ∧ e.dt = 0 ∧
      c (o.atPoint e.c e.gc) ∧ ∀ u : e.U, t (o.atPoint u.val (e.gt u))

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
