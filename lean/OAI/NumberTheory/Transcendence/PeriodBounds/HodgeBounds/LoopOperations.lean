module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticNodes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopSyntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Step
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Double
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Pages


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingLayout

open Equiv Matrix AnnularComparison
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {b : TestBlocks V} {a : Hour V I}
    (L : WindingLayout b a) {g : RouteSelection V} {ι : Type}

/-- Length at which to take Taylor data (positive also on an empty band). -/
def bar : ℕ := max 1 L.K.len
lemma le_bar : L.K.len ≤ L.bar := le_max_right ..

abbrev G (j : b.B) := (b.f j).group L.bar
abbrev F (j : b.B) := (b.f j).levels L.bar

def red (j : b.B) : L.G j →* L.Gauge j :=
  GeneralLinearGroup.map (DigitRing.low L.le_bar)

abbrev Kits := ∀ j, Jet.Kit (b.f j).C (L.F j)

def Ready (k : L.Kits) (vary : Bool) : Prop :=
  ∀ j, Jet.Ready (b.f j).C (L.F j) (k j) a.b vary

section
variable (l : ι → ℕ) (t : ι) (d : ℕ)

abbrev Area := rowReg l L.X t × rowReg l L.Y t
abbrev strip := L.Area l t × Fin d
abbrev label := L.Area l t × Bool × Fin d

def repeatBoth : Perm (L.X × L.Y) →* Perm (L.Area l t) where
  toFun e := pageBoth l e t
  map_one' := pageBoth_one ..
  map_mul' _ _ := pageBoth_mul ..

def joint : Perm L.X →* Perm (L.X × L.Y) where
  toFun e := e.prodCongr (.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Representation for Taylor matrices. -/
def rep (j : b.B) : L.G j →* Perm (L.Area l t) :=
  (L.repeatBoth l t).comp (L.joint.comp ((L.rack.permAt j).comp
    ((L.finger j).comp (L.red j))))

end

/-- Input points of the step construction (fiber coordinates),
columns for the shears. -/
structure Score (g : RouteSelection V) (R : Type) [CommRing R] where
  σ : qbar →+* R
  point (j : b.B) (i : b.rank j) (n : g.Node (b.key j) i) : L.F j →+* R
  col (j : b.B) (i : b.rank j) : b.rank j → DigitRing L.K.len

namespace Score

variable {L} {R : Type} [CommRing R] (s : L.Score g R) (k : L.Kits)
  (normalize : Bool) (C : ℕ)

/-- A shear. -/
def hit (j : b.B) (i : b.rank j) (rev : Bool) : Perm (L.X × L.Y) :=
  L.rack.hit false j rev i (s.col j i)

variable (l : ι → ℕ) (t : ι) (d : ℕ)

def pulse (j : b.B) (i : b.rank j) (rev : Bool) :
    Matrix (L.strip l t d) (L.strip l t d) R :=
  ((L.repeatBoth l t (s.hit j i rev)).prodCongr (Equiv.refl (Fin d))).pmat R

def step (j : b.B) (i : b.rank j) (x y : g.Node (b.key j) i) :
    Matrix (L.strip l t d) (L.strip l t d) R :=
  Jet.step (b.f j).C (L.F j) (k j) s.σ (L.rep l t j)
    (s.point j i x) (s.point j i y) normalize d (C * d)

def song (w : Sigma b.rank) :
    EvaluationDiagram (Matrix (L.strip l t d) (L.strip l t d) R) (g.len (b.key w.1) w.2) where
  up i := s.step k normalize C l t d w.1 w.2 i.castSucc i.succ
  down i := s.step k normalize C l t d w.1 w.2 i.succ i.castSucc
  hit := s.pulse l t d w.1 w.2

def loop : Bool → Matrix (L.strip l t d) (L.strip l t d) R :=
  tune (g.L.schedule b) (s.song k normalize C l t d)

/-- The gate. -/
def play : GL (L.label l t d) R :=
  CompositeHeights.double (s.loop k normalize C l t d false) (s.loop k normalize C l t d true)

end Score
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingLayout
