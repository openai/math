module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-!
# Hush horizontal-panel silence policy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Rush XP _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall Moray

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]

/-- For clear data at arbitrary aperture in the interval, certain
horizontal derivatives vanish: the vanishing span test on x implies
the derivative along (x,0) of every Euler polynomial vanishes. -/
structure Hush (W : Palace S) [W.Installed] (D : Daylight S) (r : Reservoir) : Prop where
  sage {P : Pulp W} {g : Rise P.l Unit} {M : Pantry g} {G : Face} {j K v o a} :
    P.Viable → G ⊆ P.face →
    M.Clear (o := P.out) D r K P.t G j v o →
    a ∈ Set.Ioo 0 (M.rate D K) →
    ∀ m H, 1 ≤ H → ∀ x, S.clock.span (S.clock.bleed (P.t.sched.paint G x)) = 0 →
      ((P.lights P.pol o (fun _ => H)).gadget frame G a
        (P.terminal P.pol).data m).V.P.Silent (duo x 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
