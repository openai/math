module

public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.PNT.Grouping
public import OAI.NumberTheory.Langlands.PlacesRational

/-! Changing index from finite places to rational primes. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Finset

variable {E : Type}

lemma grouping_rat [AddCommMonoid E] (w : Nat.Primes → E) :
    Grouping (ideals ℚ) primes (fun v => w v.p) w :=
  .equiv FinPlace.ratEquiv (fun v => v.q_rat) (fun _ => rfl)

lemma grouping_primes {K : Type} [Field K] [NumberField K] [AddCommMonoid E]
    (w : FinPlace K → E) :
    Grouping (overPrimes K) primes w (fun p => ∑ u ∈ FinPlace.placesOver K p, w u) :=
  ⟨FinPlace.p, FinPlace.placesOver K, fun _ => rfl, by simp, fun _ => rfl⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : Nat.Primes → E} {d : E} {r : Rate} {C : ℝ}

lemma HasPrimeLaw.of_rat (h : HasPrimeLaw r (ideals ℚ) (fun v => w v.p) d) :
    HasPrimeLaw r primes w d :=
  (grouping_rat _).law.mp h

lemma Sharp.of_rat (h : Sharp (ideals ℚ) (fun v => w v.p) d C) :
    Sharp primes w d C :=
  (grouping_rat _).sharp.mp h

end OAI.NumberTheory.Langlands.PNT
