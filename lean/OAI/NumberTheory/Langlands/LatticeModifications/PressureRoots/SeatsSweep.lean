module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner

/-!
# Consequences of physical, clean extension

Bundles seating at evaluations with sweep law for the local fleet.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]

@[expose] def SeatsSweep {B : Base} [B.R.Full] [SlopeTensor B.R]
    {K : LabelKit} {R : RateAtlas K} {P : PlaceTower} (f : Festival B P R) : Prop :=
  ∀ p : Nat.Primes, ∃ cen : (B.prime p).Central, letI := cen
    Nonempty (Encore (B.prime p)) ∧ (f.fleet p).SweepLaw.{0}

variable [Wires.ExtensionKit.{0,0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

lemma seatsSweep_vestibule (W : Vestibule S)
    (ext : ∃ V : Atrium S, V.toVestibule = W ∧ V.Physical ∧ V.Clean) :
    SeatsSweep W.f := by
  obtain ⟨V,rfl,_,_⟩ := ext
  intro p
  exact ⟨V.center p, seats V p, V.sweep p⟩

variable {B : Base} [B.Valid] [SlopeTensor B.R]
    {K : LabelKit} {R : RateAtlas K} {P : PlaceTower} {f : Festival B P R}

lemma seatsSweep [B.R.Grouping] [B.R.GroupingEval] (h : f.Headliner)
    (ext : ∀ (W : Vestibule S) [W.B.Valid], W.f.Headliner →
      ∃ V : Atrium S, V.toVestibule = W ∧ V.Physical ∧ V.Clean) :
    SeatsSweep f := by
  obtain ⟨_,_,_,a,_⟩ := h.tickets
  let W : Vestibule S := ⟨B,P,K,R,f,fun p => (a p).central⟩
  let : W.B.Valid := ‹B.Valid›
  exact seatsSweep_vestibule W (ext W h)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
