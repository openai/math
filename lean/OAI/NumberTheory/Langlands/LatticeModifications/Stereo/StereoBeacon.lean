module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Show

/-!
# Replaying appointments

Beacon expresses that one can match invoices along a Calendar Step:
either to an actual station via Escrow, or to a remote Career via a Pact.

This is the Movie law's `Beacon` field. A consequence for the appointment
itself is that its invoice resonates (meaning: the voices always exist
and are given by that invoice). Here we need `Escapes` to ensure a
comparison at every valid buoy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

/-- The same appointment, with different underlying mission. -/
abbrev Meeting.next (M : Meeting S W)
    (r : Mission.Run Y M.o M.l (fun _ => M.a)) : Meeting S Y :=
  ⟨M.o, M.l, M.a, r, M.b⟩

structure Beacon (s : g.Shop) : Prop where
  actual
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I} {V : UFrame J}
    {K : Career s U W} {M : Meeting S W} {wide μ} {b : U.Branch V}
    {L : Career s V (fun _ => M.o.sys)} {P : Projector K.lot L.lot b} {k}
    {w} {T : J → Terrain M.l (fun _ => M.a)} {f : L.Film w} {ν y}
    (step : Step K L P k) :
    K.Broker M wide μ →
    L.Engages T M.b f wide ν y →
    Escrow K.f b k M.run T →
      Sails step.plugged wide (K.invoice M) y ∧
      (Escapes K L b → K.Resonates M wide μ (K.invoice M))
  remote
    {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
    {U : UFrame I} {V : UFrame J}
    {K : Career s U W} {M : Meeting S W} {wide μ} {b : U.Branch V}
    {L : Career s V Y} {P : Projector K.lot L.lot b} {k}
    {r : Mission.Run Y M.o M.l (fun _ => M.a)} {ν y}
    (step : Step K L P k) :
    K.Broker M wide μ →
    L.Resonates (M.next r) wide ν y →
    Pact K.f b k M.run r →
      Sails step.plugged wide (K.invoice M) y ∧
      (Escapes K L b → K.Resonates M wide μ (K.invoice M))

lemma Career.Resonates.sail {K : Career s U W} {L : Career s V Y}
    {b : U.Branch V} {P : Projector K.lot L.lot b} {p : P.Plugged}
    {M : Meeting S W} {wide μ x} (h : K.Resonates M wide μ x)
    {y : L.Draft} (a : Sails p wide (K.invoice M) y) : Sails p wide x y := by
  intro u t v d vr Ω
  rw [← h.invoice_eq t d v]
  exact a u t v d vr Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
