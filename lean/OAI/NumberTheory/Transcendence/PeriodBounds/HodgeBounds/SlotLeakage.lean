module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DoubleLeakage
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplifiedTransport

/-!
# Leakage of the doubled gate on the full slot supply

*Arithmetic estimates* §H4d, after H4c (December 9).
Quantitative rather than little-o notation. Hedge the reading
allowing completed data (not just finite spectators).
Closely follows DoubleLeakage (and conventions of JetCost.AmplifiedTransport).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ThermalPrice ShiftedLattice Matrix Filter
open Supply SurfaceEnergy.JetCost CompositeHeights

variable {ι : Type}
variable [InterpolationSystem] {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {S : Mask (Safe b.arch)} [Mask.Full S] {L : Nook (.arch b s p) S}
  {I : L.D → Type 1}
local notation "F" => PriceSystem.arch b s p
local notation "Q" => Whole F L I
local notation "R" => Safe b.arch

abbrev PairedSlots (X : R) := Safe.const b.arch Bool ◇ X

structure SlotLeakageBound {X Y : R} (x : Q X) (y : Q Y) (A : PMat Y.post X.post) (e : ℝ) : Prop where
  easy : Easy X.post Y.post A
  bound : wLeak x y A ≤ e

abbrev SlotLeakageEstimate {X : R} (x y : Q X) (A : PMat X.post X.post) (n : ℕ) (a : ℝ) :=
  Trail (fun x y f => SlotLeakageBound x y f a) n x y A

open scoped Matrix.Norms.L2Operator in
structure SlotLeakageLaw : Prop where
  perm {X Y : R} (x : Q X) (y : Q Y) (p : ∀ i, X i ≃ Y i) :
    let g := AdmissibleGate.perm p
    let gx := (table F L).gate g x
    wLeak x y g.mat = gap gx y ∧ SlotLeakageBound x y g.mat (dist gx y)
  pair {X M : R} (x : Q X)
      {a} (ha : 0 ≤ a)
      {n m} {A B : PMat (X ◇ M).post (X ◇ M).post}
      (hA : SlotLeakageEstimate (plus x M) (plus x M) A n a)
      (hB : SlotLeakageEstimate (plus x M) (plus x M) B m a) :
    let T := X ◇ PairedSlots M
    let U i := double (A i) (B i)
    let V : PMat T.post T.post := fun i => (U i).val
    let y := plus x (PairedSlots M)
    let l := wLeak y y V
    SlotLeakageBound y y V (n * a + m * a / 2) ∧
    0 ≤ l ∧
    (∃ r, ∀ᶠ i in b.U,
      |b.t i * Real.log ‖V i‖| ≤ r ∧
      |b.t i * Real.log ‖((U i)⁻¹).val‖| ≤ r) ∧
    (∃ d : AdmissibleGate T T, d.mat = V) ∧
    ∀ d : AdmissibleGate T T, d.mat = V →
      let z := (table F L).gate d y
      vol z = vol y ∧ gap z y = l ∧ gap y z = l

def SlotLeakageProperty : Prop :=
  ∃ _ : InterpolationSystem,
    ∀ {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
      {S : Mask (Safe b.arch)} [Mask.Full S]
      (L : Nook (.arch b s p) S) (I : L.D → Type 1), SlotLeakageLaw (I := I)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
