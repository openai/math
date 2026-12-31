module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
# Bare episode return primitives

A local invariant here is concerned with the chamber at one width
domain and the recipe alone (not any paid axis). It travels through
Lens backwards to the root, and Rise in both directions within the
episode. Use with issuance of such itineraries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Cuisine Stereo Tide PIT Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {T : Theme I} {U : UFrame I} {T' : Theme J} {V : UFrame J}
variable {x : Years K T} {y : Years K T'} {t : Twin}
variable {m : T.Records} {n : T'.Records}


variable (σ : Strait t)
variable [GeneralizedBooleanAlgebra Z]

structure Room (p : x.Buttons) (s : ℕ → ℕ)
    (r : Recipe U (x.lamp m) Z) : Prop where
  sound : σ.Sound
  ready : Tide.Ready U p s t m
  ci : U.CI
  live : Tide.Live (m.station U t.face) r σ.Wide
  switching : Switching (m.station U t.face) t r σ.Wide

structure Hop {b : U.Branch V} (k : Shift x b y) (c : ℝ) (p : x.Buttons) (q : y.Buttons)
    (s : ℕ → ℕ) (r : Recipe U (x.lamp m) Z) (v : Recipe V (y.lamp n) Z) : Prop where
  air : k.Air p q s t.face m n c
  positional : k.calendar.Match m n
  stable : k.calendar.Stable
  plug : (k.calendar.harbor t.face m n).Plugged
  cross : Cross plug σ.Wide r v

structure Stair {n : T.Records} (p : x.Buttons)
    (s : ℕ → ℕ) (r : Recipe U (x.lamp m) Z) (v : Recipe U (x.lamp n) Z) : Prop where
  incl : x.Incl U p s t.face m n 1
  cross : RiseCross x t.face m n σ.Wide r v

variable {σ}

omit [GeneralizedBooleanAlgebra Z] in
lemma Stair.rise {n : T.Records} {p : x.Buttons} {s}
    {r : Recipe U (x.lamp m) Z} {v : Recipe U (x.lamp n) Z}
    (h : Stair σ p s r v) :
    Tide.Rise U t.face m t.face n :=
  ⟨h.incl.aug.face,h.incl.aug.slots,h.incl.aug.enlarges⟩

abbrev Passenger (K : Ac.{0}) [Tensor K] (Z : Type) :=
  ∀ {I : Type} {T : Theme I} (x : Years K T) (U : UFrame I) (m : T.Records),
    Recipe U (x.lamp m) Z → Prop


/-- Predicate transported along Bare return itineraries. -/
structure Holds (σ : Strait t) (R : Passenger K Z) : Prop where
  hop {I J : Type} {T : Theme I} {T' : Theme J} {U V}
    {x : Years K T} {y : Years K T'} {m : T.Records} {n : T'.Records}
    {p q s} {r : Recipe U (x.lamp m) Z} {v : Recipe V (y.lamp n) Z}
    {b : U.Branch V} {k : Shift x b y} {c} :
    Room σ p s r → Room σ q s v → Hop σ k c p q s r v →
    R y V n v → R x U m r
  stair {I : Type} {T : Theme I} {U} {x : Years K T} {m n : T.Records}
    {p s} {r : Recipe U (x.lamp m) Z} {v : Recipe U (x.lamp n) Z} :
    Room σ p s r → Room σ p s v → Stair σ p s r v →
    (R x U m r ↔ R x U n v)

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
