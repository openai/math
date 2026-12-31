module

public import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Disc
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry.Taffy
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind

/-!
# Escrow toward a stationary purchase

At a pulp and test slot:
* `Clears`: a pulse available at M on this plaque.
* `Escrow`: aggregate purchase at M certified on positive yaw sample
  (cofinal widths, dense in yaw, arbitrarily accurate).
* `Pledged`: detector stamps eligible at a larger wire system
  (finite GAL above M).

Here we define syntax and the pledging lemma:
Pledged if detector stamps issued in *smaller* system than that GAL.
Useful e.g. to pay many claims via the same issuance simultaneously.

The intended rule: under Pledged, Escrow iff Clears.
No issuance or eligibility statement here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}

namespace Solo.Pulp

variable (P : Pulp W)

def Clears (D : Daylight S) (r : Reservoir) {g : Rise P.l Unit} (Q : Pantry g)
    (K : Set S.clock.Color) (f : Face) (j : ℕ) (v : S.FanMap) : Prop :=
  ∃ R, P.Punch D r Q K f j v R

def Escrow (D : Daylight S) {g : Rise P.l Unit} (Q : Pantry g)
    (K : Set S.clock.Color) (f : Face) (j : ℕ) (v : S.FanMap) : Prop :=
  Anther.Fragrant Q D K P.t f j v (o := P.out) P.turn

def Pledged (D : Daylight S) {g : Rise P.l Unit} (Q : Pantry g)
    (K : Set S.clock.Color) (f : Face) (j : ℕ) (v : S.FanMap) : Prop :=
  ∃ (E : WireSys W.bg.N) (G : Galaxy P.seat.sys E) (e : E.Emb P.out.sys),
    e.comp G.inc = P.turn ∧ Q.Gum D K P.t f j v (o := P.out) e

end Solo.Pulp

/-- Pledge using detectors from another wire system.
For example: visiting an inventory in R; E spans R and M. -/
theorem Moray.Pantry.Gum.pledged
    {D : Daylight S} {P : Pulp W} {g : Rise P.l Unit}
    {Q : Pantry g} {K : Set S.clock.Color} {f : Face} {j : ℕ} {v : S.FanMap}
    {E R : WireSys W.bg.N} {w : R.Emb P.out.sys}
    (gum : Q.Gum D K P.t f j v (o := P.out) w)
    (G : Galaxy P.seat.sys E) (e : E.Emb P.out.sys)
    (eq : e.comp G.inc = P.turn)
    (a : R.Emb E) (h : e.comp a = w) :
    P.Pledged D Q K f j v := by
  subst w
  obtain ⟨M, count, s, ρ, cut, wax⟩ := gum
  refine ⟨E, G, e, eq, M, count, s, fun m => (ρ m).visit a, cut, ?_⟩
  exact wax

end OAI.NumberTheory.Langlands.LatticeModifications
