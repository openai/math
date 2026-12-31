module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome

/-! # Doubled scene for seasonal reading

Pair notation and basic expected properties of dome readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Scene Duo

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {D : Setting R} {f : Fan S} {T : Trait S} {N : Precision S}

namespace Season

variable (e : Season f F)

/-- Sites on a fixed label. -/
abbrev Pair := e.C.duo.Strings

def here : Set e.Pair := {x | e.Fits (mate x false) (mate x true)}

def shortfall (x : e.Pair) := e.loss (mate x false) (mate x true)

lemma shortfall_bounds (hr : 0 ≤ e.radius) {x : e.Pair} (h : x ∈ e.here) :
    e.shortfall x ∈ Set.Icc 0 e.radius :=
  (Fits.inband h hr).bounds

end Season

namespace Dome

variable (P : Dome D f) (e : Season f F)

abbrev survey (a : D.Stone) (x : e.Pair) :=
  P.read e a (mate x false) (mate x true)

/-- Some properties of vertical readings in the season.
The reading and shortfall are in physical (natural log) units. -/
structure Stationary : Prop where
  plateau :
    ∃ s, ∀ {x : e.Pair}, x ∈ e.here → ∀ y ∈ e.C.duo.ball x s, y ∈ e.here ∧
      e.shortfall y = e.shortfall x ∧ ∀ a, P.survey e a y = P.survey e a x
  stone (a : D.Stone) (z : e.C.Strings) :
    ∀ᶠ b in nhds a, ∀ x ∈ e.here,
      (∃ s > 0, mate x false ∈ e.C.ball z s) → P.survey e b x = P.survey e a x
  covariant (a : D.Stone) (x) (hx : x ∈ e.here) (g : R.JAll) :
    P.survey e a (g • x) = P.survey e (MulOpposite.op g • a) x
  scalar (a : D.Stone) (x) (hx : x ∈ e.here) :
    P.survey e a x (VDivR.scalar _) = e.L
  nonneg (a : D.Stone) (x) (hx : x ∈ e.here) {d : P.Fees} (hd : VDivR.Effective d) :
    0 ≤ P.survey e a x d

end Dome

class SteadyRoofs [Roofs] : Prop where
  survey {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {D : Setting R} {f : Fan S} {T : Trait S} {N : Precision S}
    {P : Dome D f} (hP : P.Excellent T N)
    {e : Season f F} (he : e.Active T N) : P.Stationary e

lemma Dome.Excellent.stationary [Roofs] [SteadyRoofs] {P : Dome D f} (hP : P.Excellent T N)
    {e : Season f F} (he : e.Active T N) : P.Stationary e :=
  SteadyRoofs.survey hP he

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome

open AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {D : Setting R} {f : Fan S}

variable (P : Dome D f) (e : Season f F) (a : D.Stone)

/-- Physical reading at the stated fee and aperture, excluding any
constant shift. Used in sampler challenges. -/
def fare (j : ℝ) (d : P.Fees) (x : e.Pair) :=
  P.survey e a x d - j * e.shortfall x

/-- Radial comparison for a potential on the doubled scene.
Used with potentials having floor zero globally. -/
def Recedes (u : e.Pair → EReal) : Prop :=
  ∀ x ∈ e.here, e.radius / 2 ≤ e.shortfall x → ∀ m : ℝ,
    (∀ y ∈ e.here, P.survey e a y = P.survey e a x →
      e.shortfall y = e.radius / 4 → (m : EReal) ≤ u y) →
    ↑((e.finish - e.shortfall x) / (e.finish - e.radius / 4) * m) ≤ u x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome
