module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Agreement
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cab
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hut

/-!
# Landmark test at canonical stationary episodes

A shade is just the still parameter of the episode Hut
(fixing the actual plate). This lets us state intermediate
results independently of how the shade is supplied.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open ArithmeticIntersections Arith ArithmeticShtukas Choreo Supply Emission Filter
open Cuisine Primetime Stereo Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}]

open Rush

variable (P : Stay W) {a : S.QuakeShape}
variable (t : Terrain P.l (fun _ => a)) (θ : Tune P.l a) (j : ℚ)
variable (pol : P.act.Polished)

variable {J : Type}

/-- Stationary episode (at a particular appointment). -/
abbrev fixedEp (V : UFrame J) (w : J → ℝ) : Episode P.l a V :=
  ⟨⊤,P.face,fun _ => t,t,w⟩

open Anchor in
abbrev Shade :=
  ∀ (w : ℝ) (r : P.script.Record) (u : Tokens) (X : W.bg.N.op),
    (show Sight W.shop P.out.sys from
      ⟨(P.act.issuer pol).tailor, (P.plate pol).win.view w, r, u, X⟩).Film w

abbrev shadehut (k : Shade P pol) : Hut W.shop P.out P.l :=
  ⟨(P.act.issuer pol).tailor, (P.plate pol).win, (P.plate pol).ask, k⟩

variable [Serre.Available.{0}]
variable (k : Shade P pol)

local notation "A" => P.pulp t

abbrev SummitYears (V : UFrame J) (w : J → ℝ) :=
  (P.film pol).years (fixedEp P t V w).width

abbrev flames (o : Bool → P.seat.Opals) (V : UFrame J) (w : J → ℝ) :=
  fun i => (A).glimmer pol (o i) (fixedEp P t V w).width

variable (D : Daylight S)

open Anchor

/-- Bare test at every canonical stationary episode. -/
def AtPeak (R : Passenger W.bg.N.op (Plaque S)) : Prop :=
  ∀ {J : Type} (V : UFrame J) (w : J → ℝ),
  let e := fixedEp P t V w
  let c := e.canon (P.film pol)
  e.OnAir D θ →
  e.Open (P.film pol) θ {c.card} c.data →
  ∀ r, e.High (shadehut P pol k) θ j c.data r →
    R (SummitYears P t pol V w) (stage V) c.data r

def LampTest (o : Bool → P.seat.Opals) (z : Zoom θ.pair (Plaque S))
    (V : UFrame J) (w : J → ℝ) : Prop :=
  let e := fixedEp P t V w
  let c := e.canon (P.film pol)
  e.OnAir D θ →
  e.Open (P.film pol) θ {c.card} c.data →
  ∀ r, e.High (shadehut P pol k) θ j c.data r →
    PairRoom z ((P.plate pol).buttons e.width) (fun _ => S.clock.totalDim)
      r (flames P t pol o V w) →
    PairTreaty z r (flames P t pol o V w) 1

/-- Paid test at canonical stationary episodes.
Here we allow choosing a child Year family after seeing the widths. -/
def Signal (o : Bool → P.seat.Opals) (z : Zoom θ.pair (Plaque S)) : Prop :=
  ∀ {J : Type} (V : UFrame J) (w : J → ℝ), V.CI → Tendsto w V.f atTop →
    ∃ B : J → UFrame ℕ, LampTest P t θ j pol k D o z (V.bind B) (w ∘ Sigma.fst)

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
