module

public import OAI.NumberTheory.Langlands.LatticeModifications.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical

/-!
# Encore seating

The Atrium placement at every evaluation supplies an actual seat.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

theorem seats (W : Atrium S) [W.Physical] (p : Nat.Primes) :
    letI := W.center p
    Nonempty (Encore (W.B.prime p)) := by
  let := W.center p
  have ex (e) : ∃ a : EncoreSeat (W.B.prime p), a.s.e = e := by
    obtain ⟨s,act,eq,_⟩ := W.deployed p e
    exact ⟨{ C := (W.venue p e).R.C, s := s, actual := act }, eq⟩
  choose a eq using ex
  exact ⟨⟨a,eq⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
