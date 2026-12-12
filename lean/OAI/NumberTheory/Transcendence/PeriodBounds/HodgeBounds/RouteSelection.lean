module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.TestFamily
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Patch
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Stage
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RadiusSteps

/-!
# Selecting the itineraries

Statement. *Arithmetic estimates*, paths H.6a and §11.
Inputs include a good stage (existence `HodgeSpread.stage`, `HeightSpread.stage`).
Interiors of domains suffice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open Filter

section
variable [Digit] {V : Chapel} {I : Type} {i : I}

abbrev Key (V : Chapel) := {x : V.A // x ^ 2 = -1}

def Key.showAt (j : Key V) (g : V.A →+* ℂ) : TiltedLaw.wind :=
  ⟨g j, by show _^2 = -1; rw [← map_pow, j.2]; simp⟩

def Hour.scene (a : Hour V I) (p : a.Choice i)
    (key : Key V) (c s : ℂ) : Scene V :=
  (a.place p s,key.showAt (p.σ.comp a.b), fun j => a.arg p j c)

/-- Radius-four paths, both directions. -/
def TestFamily.Fast {O : Origin V} (L : TestFamily O) (δ : ℝ)
    (x : Scene V) (j : V.J) (y : (V.f j).P.Y) : Prop :=
  L.By j (LocalRadiusStep (V.f j).P.co δ) x y

/-- Fixed itinerary choices and markings for the short runs. -/
structure RouteSelection (V : Chapel) where
  O : Origin V
  L : TestFamily O
  key : Key V
  c : ℂ
  /-- Actor region, where we have short paths. -/
  actor : Set (Scene V)
  mark (j : V.J) : Scene V → (V.f j).P.Y
  compact : IsCompact actor
  /-- Neighborhood radius for s motion. -/
  r : ℝ
  good : 0 < r
  δ : ℝ
  positive : 0 < δ
  performs (j : V.J) (x) (h : x ∈ actor) :
    ∀ᶠ z in nhds x, ContinuousAt (mark j) z ∧ L.Fast δ z j (mark j z)

def RouteSelection.Minted (g : RouteSelection V) : Prop := g.L.Minted

def Hour.TunedIn (a : Hour V I) (p : a.Choice i) (g : RouteSelection V) : Prop :=
  ∀ s : ℂ, ‖s‖ < g.r → g.L.Clear (a.scene p g.key g.c s) g.δ

def Hour.Acts (a : Hour V I) (p : a.Choice i) (g : RouteSelection V) : Prop :=
  ∀ s : ℂ, ‖s‖ < g.r → a.scene p g.key g.c s ∈ g.actor

structure RouteSelection.Fits (g : RouteSelection V) (m : Stage V) : Prop where
  nz : g.c ≠ 0
  small : ‖g.c‖ < m.r
  sub : g.r ≤ m.size

end

/-! ## Claims -/

/-- H paths. -/
def HodgeRouteSelection : Prop :=
  ∀ [Digit] {V : Chapel} [T2Space V.T] {I : Type} [Finite I] {ι : Type}
    {u : Ultrafilter ι} {a : ι → Hour V I},
    HodgeSpread ↑u a →
    ∀ (ref : I) (O : Origin V)
      (m : Stage V), (∀ᶠ n in u, (a n).AdmissibleStage m) →
    ∀ c : ℂ, c ≠ 0 → ‖c‖ < m.r →
    ∃ g : RouteSelection V, g.O = O ∧ g.c = c ∧ g.Fits m ∧ g.Minted ∧
    ∃ θ : ℝ, 0 < θ ∧
      ∀ᶠ n in u, ∃ s : Slice (a n).leaf, s.Thick θ ∧
        (∀ i p, s.Has p → (a n).TunedIn (i := i) p g) ∧
        (∀ p, s.Has p → (a n).Acts (i := ref) p g)

/-- §11 paths. -/
def HeightRouteSelection : Prop :=
  ∀ [Digit] {V : Chapel} [T2Space V.T] {I : Type} [Nonempty I] {ι : Type}
    {u : Ultrafilter ι} {a : ι → Hour V I},
    HeightSpread ↑u a →
    ∀ (O : Origin V)
      (m : Stage V), (∀ᶠ n in u, (a n).AdmissibleStage m) →
    ∀ c : ℂ, c ≠ 0 → ‖c‖ < m.r →
    ∃ g : RouteSelection V, g.O = O ∧ g.c = c ∧ g.Fits m ∧ g.Minted ∧
      ∀ᶠ n in u, ∀ i (p : (a n).Choice i), (a n).TunedIn p g ∧ (a n).Acts p g

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
