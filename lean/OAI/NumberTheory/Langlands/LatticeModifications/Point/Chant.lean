module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Curve
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Potluck

/-!
# Thermal artifact

One command per non-terminal shade (hi, lo). Wage multiplier;
one has all the way up to full wage. Each Touch where some offer
has nonflat tip calls up a Receipt on each of these commands. All
in vertical units. The Receipt uses a nearby node in the bean.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

abbrev Hot (I : Type*) [Top I] := {c : Shade I // c ≠ Shade.tip}
abbrev Hot.idx {I : Type*} [LinearOrder I] [OrderTop I] (x : Hot I) := x.val.idx

namespace Buffet

open Wall Ordnance

variable (b : Buffet)

def dose {I : Type*} [Top I] (T : I → ℝ) (x : Hot I) :=
  match x.val with
  | .hi .. => b.W
  | .lo i _ => b.B / (T i - 1)
  | _ => 0

def stretch {J : Type*} : Option J → ℝ := courses b.D 1

variable {R : Roster} {S : Shape R} {A : Ordnance S}

-- number of courses fixed by dimension
abbrev plates (p : Pantry A) := Fin (portions S.dim) × Hot p.I
abbrev Slots (p : Pantry A) := Option (plates p)

variable (p : Pantry A) (T : p.I → ℝ) (m : p.V → ℝ)

def call (d : Slots p) (x : Hot p.I) :=
  b.stretch d * T x.idx

def tariff (z : p.X.Fingers) (n : p.w.Node) :=
  ∑ v, m v * p.w.x z v (p.w.F.idx n)

structure Slip (x : plates p) (d : Slots p) (z : p.X.Fingers) (n : p.w.Node)
    (u share : ℝ) : Prop where
  near : p.P * (b.call p T d x.2 * u) ≤ p.w.reach z n
  small (v) : p.w.x z v (p.w.F.idx n) ≤ p.w.K * (b.call p T d x.2 * u)
  earn (tax) : (p.w.F.idx n = x.2.idx → tax = 0) →
    (x.2.idx < p.w.F.idx n → 3 * (b.call p T d x.2 * u) ≤ tax) →
    share ≤ b.dose T x.2 * max 0 (tariff p m z n + tax)
  fair : d = some x → p.w.F.idx n = x.2.idx ∧ share = b.dose T x.2 * tariff p m z n

/-- The promises about every non-flat touch. -/
structure Chant (U : p.r.Labels) (u : ℝ) {Y : A.Rig} (e : p.X.Arrow Y)
    (a : Potluck Y.farm (plates p)) : Prop where
  reads {y d} : a.occurs y d → ∀ x, ∃ n, b.Slip p T m x d (e.drop y) n u (a.share y (some x))
  heard : ∃ h, p.r.Echo p.album U p.r.bound h ∧ ∀ y d, a.occurs y d →
    b.stretch d * u ≤ p.r.boost * y.eval h

/-- Desired polarization for the full and the reserve. -/
def whole := (b.N * b.W) • p.H
def reserve := ((b.N-1) * b.W) • p.H

end Buffet

structure Tight {I : Type*} [Top I] (T : I → ℝ) (Z : ℝ) : Prop where
  rich : 2 ≤ Z
  all (i) : T i ∈ Set.Icc 1 Z
  early (i) : i ≠ ⊤ → 2 ≤ T i

end OAI.NumberTheory.Langlands.LatticeModifications.Point
