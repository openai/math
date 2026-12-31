module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.OpenTill.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.Performer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Policy
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Opening.Matinee

/-!
# Service and rights

For stationary Persona (P5 vertical), gates and pricing estimates.
With service from the smeltery, it still takes rights for the full
package. The policy can yield rights even from a null-discrepancy placement
(on the given positive mask); we may as
well use the empty one.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands

set_option autoImplicit false
open LatticeModifications Lander Author Clearance
open ArithmeticShtukas Latitude Mountain
open Iris DG Supply PIT Cache Sweep Probe Emission
open BoxOffice Beacon
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}] [MintLaw] [RoofLaw] [PricingAPI]

variable [LocalCore C] [SemTensor C] [TailTensor C] {B : BoxOffice.Board}
  {a : Persona b y} {D : Domain S.clock}
  {o : Thermo a.twin} {r : b.Streets}

variable [Beacon.PolicyLaw]

theorem Performer.openTill (act : a.Performer B) (h : a.Standing D o)
    (pos : 0 < S.clock.totalDim) (cover : (Iris.broadcast S B.c).Coverage)
    (service : x.Smeltery b.H (Iris.broadcast S B.c)) :
    a.OpenTill (Iris.broadcast S B.c) D o r := by
  refine ⟨h, pos, cover, ?_, service⟩
  intro τ pq pm
  -- No payment needed: an empty placement already suffices.
  obtain ⟨_, _, _, _, layout, px, py, free⟩ :=
    act.matinee h.weathered pm ⟨⟨0, 0, 0⟩, 0⟩ (le_refl 0)
  have policy := PolicyLaw.issue r layout (px := px) (py := py) h act cover pm free
  exact policy.right _ _ pq

variable [CareerLaw] [CharterLaw] [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw] [KiteAPI]
    [EnlargeLaw] [BareLaw]

theorem terminalAuth_of_mail {H} (m : x.Mail H B)
    (pos : 0 < S.clock.totalDim) (cover : (Iris.broadcast S B.c).Coverage)
    (service : x.Smeltery H (Iris.broadcast S B.c)) :
    x.TerminalAuth H (Iris.broadcast S B.c) := by
  intro I U y b eq a D o h r
  subst H
  have act := h.weathered.playing.performer m h.weathered.ci
  exact (act.openTill h pos cover service).responds

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
