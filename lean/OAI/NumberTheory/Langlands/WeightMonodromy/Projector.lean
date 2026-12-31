module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Slots
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Map
public import OAI.NumberTheory.Langlands.BandPhase
public import OAI.NumberTheory.Langlands.MeasureDefs
public import OAI.NumberTheory.Langlands.EN.UltraGeo
public import OAI.NumberTheory.Langlands.EN.Em.Lattice

/-!
# Thick jet projectors

Core of the Jets/Fold API. First project thick ramps and rectangles as
emitters onto tiles (all widths); the ramp projections are characterized
exactly by the finite slots, so the candidate method of pressure bounds
reads the actual ramps. Then read the projectors in window systems,
which gives canvases. Here we start with the emitter-level API for pressure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN

namespace Thick

/-- Scaling rates for the thickness ultralimit. -/
abbrev temp : ULScale ℕ := ⟨N, N, N_pos, N_pos⟩

/-- A geometric thickness ultralimit. -/
abbrev GeoLimit (gs : ℕ → Geo finiteKit) (G : Geo kit) :=
  GeoUL family.lens temp gs G

end Thick

namespace Jets

open Thick Filter

/-- Projection output for one tile coordinate system and one label field.
The spectroscopy parameters are implicit (place, chosen embedding). -/
structure Projection (G : Geo kit) (K : GField) (p : Nat.Primes) where
  plus : (D : ℝ) → StepProfile K.G → Digits → ℝ → Em G (tile K p D).label
  ramp : (D : ℝ) → Band K.G → ℝ → ℝ → Em G (tile K p D).label

/-- Projector for a thick local geometry at rational prime q. -/
structure Projector (G : Geo kit) (q : ℕ) [Fact q.Prime] where
  project (K : GField) (σ : K →+* Cp q) (p : Nat.Primes) : Projection G K p

variable {gs : ℕ → Geo finiteKit} {G : Geo kit} {K : GField} {p : Nat.Primes}

def Projection.rect (C : Projection G K p) (D : ℝ) (x : StepProfile K.G) :=
  C.plus D x 0

/-- A candidate presented by finite readers of literal ramp.
Width w is the limiting order, t is the top. -/
def Tests (L : GeoLimit gs G) (S : ∀ j, Slots (gs j) K)
    (p : Nat.Primes) (D : ℝ) (J : Band K.G) (w t : ℝ)
    (q : State G (tile K p D).label.lab) : Prop :=
  ∃ qs, L.Rep qs q ∧
    ∀ᶠ j in U.f, LowAll (qs j) 0 ∧
      ((S j).ramp J Set.univ (steps w j) (t * N j)).Reads (qs j) (literal K p D j)

/-- The minimum reading and its pressure curve. -/
structure Candidate [EmCore G] (L : GeoLimit gs G) (S : ∀ j, Slots (gs j) K)
    (p : Nat.Primes) (D : ℝ) (J : Band K.G) (w t : ℝ)
    (Y : Em G (tile K p D).label) : Prop where
  tests : Tests L S p D J w t Y.state
  emit {q} : Tests L S p D J w t q → Emits (tile K p D).label q Y.state
  low : 0 ≤ Y
  high : Y ≤ Em.c G _ t
  trim {h : ℝ} : 0 ≤ h → h ≤ t →
    rk (Y ⊓ Em.c G _ h) = h * (w * J.mass) * (1 - h / (2*t))

variable [EmCore G]

/-- For zoom auxiliaries we only need candidates for short requests. -/
def ShortTests (L : GeoLimit gs G) (S : ∀ j, Slots (gs j) K) (p : Nat.Primes) : Prop :=
  ∀ D J w t, 0 < w → 0 < t → (J : Band K.G).span ≤ Real.log (p : ℕ) →
    w * Real.log (p : ℕ) ≤ D →
    ∃ Y, Candidate L S p D J w t Y

namespace Projection

/-- Bridge to pressure bounds, for any fitted band. -/
structure Testing (C : Projection G K p) (L : GeoLimit gs G) (S : ∀ j, Slots (gs j) K)
    (phase : PhaseData K.G) : Prop where
  candidate (D J w t) : 0 < w → 0 < t → phase.cost (J.profile w) ≤ D →
    Candidate L S p D J w t (C.ramp D J w t)
  ramp_le (D J w t) : C.ramp D J w t ≤ C.rect D (J.profile w) t
  le_ramp (D J w t u) : 0 ≤ u → u ≤ 1 →
    C.rect D (J.profile (u*w)) ((1-u)*t) ≤ C.ramp D J w t

/-- Prefix containment at positive, possibly short depth when peak fits
strictly in prefix. -/
def Precise (C : Projection G K p) (phase : PhaseData K.G) (q : Nat.Primes) : Prop :=
  ∀ D x w, 0 < w → (∀ r, phase.peak x r * phase.L < w * phase.e) →
    ∃ t : ℝ, 0 < t ∧ ∀ h ≤ t,
      C.rect D x h ≤ C.plus D 0 (.single q w) h

end Projection

namespace Candidate

variable {L : GeoLimit gs G} {S : ∀ j, Slots (gs j) K}
  {D : ℝ} {J : Band K.G} {w t : ℝ}
  {Y Z : Em G (tile K p D).label}

lemma le (h : Candidate L S p D J w t Y) (e : Tests L S p D J w t Z.state) : Y ≤ Z :=
  h.emit e

lemma unique (h : Candidate L S p D J w t Y) (k : Candidate L S p D J w t Z) : Y = Z :=
  le_antisymm (h.le k.tests) (k.le h.tests)

lemma rank (h : Candidate L S p D J w t Y) (ht : 0 < t) :
    rk Y = t * (w * J.mass) / 2 := by
  have e := h.trim ht.le le_rfl
  rw [inf_eq_left.mpr h.high] at e
  rw [e]
  field_simp
  ring

lemma sq_le (h : Candidate L S p D J w t Y) (ht : 0 < t) :
    dist Y.state 0 ^ 2 ≤ t * (t * (w * J.mass) / 2) := by
  have h₀ : 0 ≤ Y := h.low
  rw [← Em.state_zero, Em.dist_state, dist_comm,
    ← h.rank ht, ← sub_zero (rk Y), ← Em.rk_zero (G := G) (A := (tile K p D).label)]
  exact Em.ordered_sq ht.le h₀ (by rw [Em.shift_origin]; exact h.high)

end Candidate

end Jets
end OAI.NumberTheory.Langlands.WeightMonodromy
