module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Remark
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.String.Mood
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

/-!
# Updraft criterion

A form of the anchor improvement used for escape at long speeds. A low
pose need not be anchored initially; we replace it by a string near a
fixed template, retaining a price guarantee on its trace (terminal degree
vector and, on dormant orbits, also the reduced terminal lattice).
Stated as a property of a limiting venue, with uniform finite
requests, under sweep (`Forecast`). The replacement output may employ
a new sweep — but still a full `Forecast` — since a change of marking may
be involved. The price guarantees concern its values after canopy voltage
correction, not just the forecast observable `rain`. This precision
matters when recovering secant slopes.

The property here targets venues with just one used slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Gale Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {Z : Finset ℕ} {v : Venue l y}

namespace Gale

variable {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {H P ε : ℝ} {n' : ℕ}

def Forecast.bar (f : Forecast v Z rain allowed w H P ε n') (c : Camp v Z) (d : c.D) :=
  f.u c d + cost w (c.volt d)

/-- Basic preconditions for escape at pose a. -/
structure ClimateAt (rain : v.Pose Z → ℝ) (allowed : Set (v.Pose Z))
    (ε : ℝ) (n N : ℕ) (a : v.Pose Z) : Prop where
  nonneg (x) : 0 ≤ rain x
  invariant (x : v.Pose Z) (j) : rain (x.remark j) = rain x
  remark {x : v.Pose Z} (hx : x ∈ allowed) (j) : x.remark j ∈ allowed
  error : ε ∈ Set.Icc 0 1
  tier : a.Tier n
  admits {x : v.Pose Z} (eq : x.offset = a.offset) (h : x.Tier N) : x ∈ allowed

/-- Output price guarantees for the pose b and its trace. -/
structure Forecast.Up (f : Forecast v Z rain allowed w H P ε n')
    (k : Z) (s : Bool) (m h : ℕ) (C : ℝ) (a b : v.Pose Z) (d : ℝ) : Prop where
  offset : b.offset = a.offset
  tier : b.Tier m
  input : d ≤ rain a + ε * H
  high {c : Camp v Z} (hc : c.Good P n') {z : c.D} (eq : c.pose z = b) : f.bar c z ≤ d + C
  low {c : Camp v Z} (hc : c.Good P n') {z : c.D} (ht : (c.pose z).Tier h)
      (label : (c.pose z).label = b.label) (off : (c.pose z).offset = b.offset)
      (spirit : (((c.pose z).pair k).string s).spirit = ((b.pair k).string s).spirit) :
    d - C ≤ f.bar c z

end Gale

namespace Venue

def Updraft (v₀ : Venue l y) (w : Arrays S Z) (k : Z) (s : Bool) : Prop :=
  ∃ (x : (v₀.quake k).String s) (t P₀ : ℝ), ∀ P ≥ P₀, ∃ C > (0 : ℝ),
    ∀ n, ∃ m, ∀ h, ∃ N, ∀ n' ≥ N,
      ∀ (v : Venue l y), TagSynch t (v₀.tag k) (v.tag k) →
        ∀ rain allowed H ε, Forecast v Z rain allowed w H P ε n' →
        ∀ a, ClimateAt rain allowed ε n N a →
        ∃ (f : Forecast v Z rain allowed w H P ε n'), ∃ b d,
          f.Up k s m h C a b d ∧ Synch 1 x ((b.pair k).string s)

end Venue

/-- The target property at all unary open neutral venues. -/
def FieldSetup.Scope.Upwind (l : S.Scope p) : Prop :=
  ∀ {y Z} (v₀ : Venue l y) (w : Arrays S Z) (k : Z), (∀ i : Z, i = k) →
    (v₀.quake k).Open → (∀ s, Neutral l.perm ((y k).arr s).profile.word) →
    ∀ s, v₀.Updraft w k s
