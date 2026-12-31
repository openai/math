module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots

/-!
# Word eligibility for visibility lifts

Two stages of markers: carrier marker and a slightly earlier
'increment marker'. Require regular markers. The latter is still spare,
so we can treat it as an increment inserted into a stamped word.
Satellite unmarked payload must be available before either marker.

We use `Station.onSlots`, but the predicates on the payload only
use stock fields of the substations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Supply Filter

variable {I : Type}

/-- Final marker eligible for challenges. -/
structure Final (s : Station I) (m : I → Marker) : Prop
    extends FinalMarker s.U s.K s.F m where
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)

/-- Spare marker, also eligible. -/
structure Early (s : Station I) (v : I → Marker) : Prop where
  valid : ∀ᶠ i in s.U.f, (v i).For s.F ∧ (v i).word ⊆ (s.K i).tokens
  gate : ∀ᶠ i in s.U.f, s.Gate (v i)
  spare : Spare s.U (fun i => (v i).word)

/-- Signed payload of positive width. -/
structure Payload (s : Station I) (x : Qty) (A : I → Tokens) : Prop where
  white : s.F.White x
  usage : Usage s.U s.K s.F (fun _ => Set.univ) A
  approaches : Approaches s.U s.F (fun i => (A i).width) x

/-- Marked payload. -/
def mark (m : I → Marker) (A : I → Tokens) : I → Tokens :=
  fun i => (m i).word ∪ A i

/-- Call for the lift: two markers, the payloads for increment
and final satellite. -/
structure Call (I : Type) where
  m : I → Marker
  v : I → Marker
  inc : I → Tokens
  sat : I → Tokens

namespace Call

abbrev delta (q : Call I) (S : Finset ℕ) :=
  mark (Slots.markers q.v S) q.inc

abbrev full (q : Call I) (T : Finset ℕ) :=
  mark (Slots.markers q.m T) q.sat

abbrev earlySat (q : Call I) (T : Finset ℕ) :=
  mark (Slots.markers q.v T) q.sat

def extra (q : Call I) (S T : Finset ℕ) : I → Tokens :=
  fun i => q.delta S i ∪ q.full T i

/-- Eligibility: increment plain, satellite only signed. Both ready
early. -/
structure Valid (q : Call I) (s : Station I) (S T : Finset ℕ)
    (x y : Qty) : Prop where
  finalMark : Final s q.m
  early : Early s q.v
  increment : Payload (s.onSlots S) x q.inc
  plain : ∀ᶠ i in s.U.f, (q.inc i).Plain
  satellite : Payload (s.onSlots T) y q.sat
  inc_before : ∀ᶠ i in s.U.f, (s.K i).Before (q.inc i) (q.v i).word
  sat_before : ∀ᶠ i in s.U.f, (s.K i).Before (q.sat i) (q.v i).word

/-- With positive satellite. -/
structure AmberCall (q : Call I) (s : Station I) (S T : Finset ℕ)
    (x y : Qty) : Prop extends q.Valid s S T x y where
  sat_plain : ∀ᶠ i in s.U.f, (q.sat i).Plain

end Call

/-- A marked word of strictly positive nominal width.

Slightly strengthen `Mark` as the slot inequalities use actual
limiting widths. Uses the gate, but otherwise independent of station
billing knobs. -/
structure Node (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop where
  white : s.F.White x
  approaches : Approaches s.U s.F (fun i => (A i).width) x
  allowed : Allowed s.U s.K s.F A
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).For s.F
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  spare : RoleSpare s.U A

/-- Plain (positive) node for activation tests. -/
structure Amber (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop
    extends Node s x A m where
  plain : ∀ᶠ i in s.U.f, (A i).Plain

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
