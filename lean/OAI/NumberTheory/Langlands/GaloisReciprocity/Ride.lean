module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.GearScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Spin

/-!
# Tape rides within and between venues
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Blend Filter
open scoped Topology


variable {I : Type} {L : ℝ}

structure Ride {R : I → Arith} {P : ∀ i, PrimePlaces (R i)} {S : Arith}
    (T : ∀ i, ETape (P i) L) (Q : PrimePlaces S) where
  M : Loom P Q
  w : Warp M
  tape : ETape Q L
  route : M.Route T tape
  good : w.Good
  spins : M.Spins
  valid : tape.Valid

namespace Ride

variable {R : Arith} {P : PrimePlaces R} {S : Arith} {Q : PrimePlaces S}

abbrev Solo (T : ETape P L) (Q : PrimePlaces S) :=
  Ride (fun _ : Unit => T) Q

/-- Geometry and mixing specifications for unary transport. -/
structure Single {T : ETape P L} (r : Solo T Q) (z : Lens) : Prop where
  lens : r.M.lens = z
  support : r.M.mix.support = ⊤
  mass : 0 < r.M.mix.mass

/-- Mixing specifications for pair transport. -/
structure Pair {T : Bool → ETape P L} (r : Ride T P) : Prop where
  lens : r.M.lens = .id
  support : r.M.mix.support = ⊤
  value {f x} : r.M.mix.has f x → x = f false + f true

/-- Mixing specifications for limit transport. -/
structure Limit {R : I → Arith} {P : ∀ i, PrimePlaces (R i)}
    {T : ∀ i, ETape (P i) L} (r : Ride T Q) (U : UFrame I) : Prop where
  lens : r.M.lens = .id
  support : r.M.mix.support = U.f
  value {f x} : r.M.mix.has f x → Tendsto f U.f (𝓝 x)

end Ride

class RideAPI : Prop where
  amplify (B : Base) [B.Valid] {L : ℝ} (T : ETape B.P L) (h : T.Valid) {x : ℝ} (hx : 0 < x) :
    ∃ r : Ride.Solo T B.P, Ride.Single r .id ∧ r.tape.mult = x
  travel (B : Base) [B.Valid] {L : ℝ} (T : ETape B.P L) (h : T.Valid) (d : ℝ) :
    ∃ r : Ride.Solo T B.P, Ride.Single r (.travel d)
  pair (B : Base) [B.Valid] {L : ℝ} (T : Bool → ETape B.P L) (h : ∀ b, (T b).Valid) :
    ∃ r : Ride T B.P, r.Pair
  zoom {L : ℝ} {f : Fixture L} (v : Venue f) (z : Lens) :
    ∃ v' : Venue f, ∀ (T : ETape v.B.P L), T.Valid →
      ∃ r : Ride.Solo T v'.B.P, Ride.Single r z ∧ r.M.mix.mass = 1
  limit {I : Type} (U : UFrame I) [U.CI] {L : ℝ} {f : Fixture L} (v : I → Venue f) :
    ∃ v' : Venue f, ∀ (T : ∀ i, ETape (v i).B.P L),
      (∀ i, (T i).Valid) → (∀ i, (T i).mult = 1) →
      ∃ r : Ride T v'.B.P, r.Limit U

theorem RideAPI.contract [RideAPI] {f : Fixture L} (v : Venue f) (k : {x : ℝ // 0 < x}) :
    ∃ v' : Venue f, ∀ (T : ETape v.B.P L), T.Valid →
      ∃ r : Ride.Solo T v'.B.P, Ride.Single r (.contract k) := by
  obtain ⟨v',h⟩ := RideAPI.zoom v (.contract k)
  refine ⟨v', fun T ht => ?_⟩
  obtain ⟨r,s,_⟩ := h T ht
  exact ⟨r,s⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
