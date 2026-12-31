module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Shooting engagement

Inputs for raw price floor laws. A larger face `f` controls the terrain,
and the wheel uses the palette `g`. The dials are not set here yet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open CategoryTheory.Langlands

open Filter Supply Costume Emission Lander Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace Still

structure Engaged (a : Still x U t) (H : Fleet R p) (Pch : Legend.Patch l)
    (dim : Finset ℕ → ℝ → ℝ) (e : Eagle s Ω) (f g : Face) : Prop where
  warm : P.Warm (H.ore S)
  fits : Terrain.Fits f t
  booked : a.shot.Booked f
  wages : a.shot.Wages H Pch dim f
  width : 1 ≤ a.W
  sub : g ⊆ f
  slots : g.slots = s.slots
  covers : a.d.Covers g
  eagle : e.Valid
  patch (d : Bool) : Pch.OpenAt (e.P.legend y (s.slot d)) t.venue

end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
