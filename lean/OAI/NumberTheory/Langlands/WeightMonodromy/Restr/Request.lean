module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Budget
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Requests

Arithmetic parameters for the universal restriction diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

/-- A request at label field K and measured field P. -/
structure Request (K P : GField) where
  le : K ≤ P
  primes : Finset Nat.Primes
  coords : Finset Nat.Primes
  anchor : Nat.Primes

namespace Request

variable {K P : GField} (r : Request K P)

open Classical in
def places : Finset (FinPlace P) := r.primes.biUnion (FinPlace.placesOver P)

@[simp] lemma mem_places (v : FinPlace P) : v ∈ r.places ↔ v.p ∈ r.primes := by simp [places]

/-- Places in the diagram. -/
abbrev V := ↥r.places

/-- Horizontal coordinates. Includes one spare (`none`). -/
abbrev A := Option r.coords

/-- Restricted finite place of K. -/
def place (v : r.V) : FinPlace K :=
  v.val.restrict (GField.incl r.le)

def addr (p : Nat.Primes) : Option r.A :=
  if h : p ∈ r.coords then some (some ⟨p, h⟩) else none

/-- Arithmetic world with all places of P over the requested primes. -/
def world : World r.V r.A K.G where
  n v := v.val.toPlace.weight
  addr v := r.addr v.val.p
  L v := Real.log v.val.p.val
  frob v := Equiv.mulLeft ((r.place v).arFrob ℚ)
  ordinary := {v | (FinPlace.ratEquiv.symm v.val.p).Unram K}
  span := 1/10

structure Valid : Prop where
  large : 29 ≤ r.anchor.val
  unram : (FinPlace.ratEquiv.symm r.anchor).Unram K

def budget (C : ℝ) : Budget K.G :=
  Budget.arith K C (Real.log r.anchor.val)

end Request

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
