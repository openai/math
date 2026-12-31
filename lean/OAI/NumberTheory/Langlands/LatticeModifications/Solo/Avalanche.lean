module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Nativity
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Squall

/-!
# Qualification descending

For a thinner palette or another pad. This is *not*
claiming pull all along the direct route for a purchased price;
see instead Cutting (Bias).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture DG _root_.CategoryTheory Pair Illum Rush Cryos
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}] [Db.Law]

namespace Pulp

variable {W : Palace S} (P : Pulp W)

abbrev snowLight := W.hall.globe P.seat.dress

variable {I : Type} {U : UFrame I}

/-- Doesn't involve choices of kiosk. -/
structure Descends (mode : Seal.Mode) (G₀ G : Face) (i j : P.SeatPad U)
    (e : (P.chapel G₀ i mode).C ⟶ (P.chapel G j mode).C) : Prop where
  thrift {ψ n} : Thrift (P.chapel G j mode).P n ψ →
    Thrift (P.chapel G₀ i mode).P n (ψ ∘ e.obj)
  bora {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
      {a : TFun N P.snowLight.H} {χ h} :
    Bora P.snowLight mode P.ask G P.face j a χ h →
    Bora P.snowLight mode P.ask G₀ P.face i a (χ ∘ e.obj) (fun k ↦ h k ∘ e.obj)
  squall {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
      {a : TFun N P.snowLight.H} {χ h n} :
    Squall P.snowLight mode P.ask G P.face j a χ h n →
    Squall P.snowLight mode P.ask G₀ P.face i a (χ ∘ e.obj) (fun k ↦ h k ∘ e.obj) n
  /-- Simultaneous at both speeds: descent moves around this square. -/
  slab : Lab.Slab U (fun _ ↦ P.chapel G₀ i mode) (fun _ ↦ P.chapel G j mode)
    e (P.snowLight.accel mode P.ask G₀ P.face i) (P.snowLight.accel mode P.ask G P.face j)
    (fun _ ↦ e)

omit [VelocityKit] in
variable {P} in
lemma Descends.gale {mode G₀ G} {i j : P.SeatPad U} {e}
    (d : P.Descends mode G₀ G i j e)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {a : TFun N P.snowLight.H} {χ n}
    (g : Gale P.snowLight mode P.ask G P.face j a χ n) :
    Gale P.snowLight mode P.ask G₀ P.face i a (χ ∘ e.obj) n := by
  obtain ⟨_, s⟩ := g
  exact (d.squall s).gale

abbrev snowWalk (mode : Seal.Mode) (G : Face) (i j : P.SeatPad U) :=
  (bareDepot W.bg.N.op mode).walk (P.seat.years I) (P.patch I) G P.face i j

end Pulp

structure Avalanche (W : Palace S) (c : Census) : Prop where
  walk (mode : Seal.Mode) {P : Pulp W} {G : Face} {I : Type} {U : UFrame I} {i j : P.SeatPad U} :
    P.Viable → G.Nonempty → U.CI → P.seat.sys.Attained →
    (P.patch I).Fits ⊤ G P.face i → (P.patch I).Fits ⊤ G P.face j → i.tempo ≤ j.tempo →
    P.Descends mode G G i j (P.snowWalk mode G i j)
  enter (mode : Seal.Mode) {P : Pulp W} {G₀ G : Face}
      {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g} {k : Crown d} {n : ℕ}
      {I : Type} {U : UFrame I} {j : P.SeatPad U} :
    P.Brief z G n k c → P.Thin G₀ G → U.CI → P.seat.sys.Attained →
    (P.patch I).Fits ⊤ G P.face j →
    P.Descends mode G₀ G j j (P.rankEntry mode G₀ G j)
  proxy (mode : Seal.Mode) {P : Pulp W} {G₀ G : Face}
      {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g} {k : Crown d} {n : ℕ}
      {I : Type} {U : UFrame I} {i j : P.SeatPad U} :
    P.Brief z G n k c → P.Thin G₀ G → U.CI → P.seat.sys.Attained →
    (P.patch I).Fits ⊤ G₀ P.face i → (P.patch I).Fits ⊤ G P.face j → i.tempo ≤ j.tempo →
    P.Descends mode G₀ G i j (P.snowWalk mode G₀ i j ≫ P.rankEntry mode G₀ G j)
  counts {mode : Seal.Mode} {P : Pulp W} {G : Face} {I : Type} {U : UFrame I} {i : P.SeatPad U} {χ} :
    Bora P.snowLight mode P.ask G P.face i (TFun.id _) χ (fun _ ↦ χ) →
    Counts P.snowLight U G i.data mode χ

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
