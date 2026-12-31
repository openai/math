module

public import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Hologram
public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray Anther KH Filter
open scoped _root_.Topology
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
variable [HaveSun] [Wires.ExtensionKit.{0,0}] {W : Palace S}

/-- A statement-schema. Upgrade sparse approximability at M plus point credentials
over E to actual clearance at M. -/
structure Glee (W : Palace S) (D : Daylight S) (r : Reservoir) : Prop where
  rise {p : Pulp W} [p.seat.sys.Attained]
    {g : Rise p.l Unit} {P : Pantry g} {K f j v} :
    p.Viable → f ⊆ p.face → P.Gate r K p.t f j →
    Fragrant P D K p.t f j v p.turn →
    ∀ {E} (G : Galaxy p.seat.sys E) {e : E.Emb p.out.sys},
      e.comp G.inc = p.turn →
      P.Gum D K p.t f j v e →
        ∃ R, p.Punch D r P K f j v R
  hull {p : Pulp W} [p.seat.sys.Attained]
    {g : Rise p.l Unit} {P : Pantry g} {K f j v} :
    p.Viable → f ⊆ p.face → P.Gate r K p.t f j →
    Fragrant P D K p.t f j v p.turn →
    ∀ {E} (G : Galaxy p.seat.sys E) {e : E.Emb p.out.sys},
      e.comp G.inc = p.turn →
      P.Gum D K p.t f j v e →
      ∀ {R}, P.Clear D r K p.t f j v (get e R) →
        p.Punch D r P K f j v (G.holo R)

end OAI.NumberTheory.Langlands.LatticeModifications
