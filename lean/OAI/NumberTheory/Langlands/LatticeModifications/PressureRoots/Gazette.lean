module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.CloudReady.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Newsstand
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Mates
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Flume

/-!
# Pressure results

`Gazette`: main Pressure assertions,
given a lab at a donor. Concrete crop and costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Wall
open scoped Flume

variable [Flume]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

namespace Word

variable (w : Word l) {D : Diadem w.rise} {op : D.Opens}

abbrev ledger (D : Diadem w.rise) := D.A.belt (l.trace w.a.slots)

/-- Measured calibration, density and chamber polarization. -/
def view (t : D.Header op) (X : D.Rig) (hx : t.On X.cell) : Column X where
  C := (w.ledger D).crop X
  σ := w.s.sigma w.a
  L := (t.color X.cell hx).price w.printColor

structure Issue (D : Diadem w.rise) (op : D.Opens) (Λ : Lab S p) : Prop where
  -- Readiness for degree theory, model conventions and existence
  forge : D.A.Forge
  epoch : ∃ e : D.A.Epoch, e.ledger = w.ledger D
  cloud : D.A.CloudReady (w.ledger D)
  exists_header : ∃ t : D.Header op, guild.accept _ _ t
  models (t : D.Header op) : guild.accept _ _ t → t.Valid ∧ ∃ X : D.Rig, t.On X.cell
  -- Pressure results
  edition (t : D.Header op) : guild.accept _ _ t → ∀ X hx, w.Edition D X (w.view t X hx) Λ

end Word

/-- Pressure bounds, saturation and growing widths; calibration, rank and energy. -/
structure Gazette (w : Word l) (Λ : Lab S p) (min : Threshold) : Prop where
  average : (l.setting w.a.slots).Average (l.trace w.a.slots)
  bulletin : Λ.Bulletin w
  has_issue : ∃ D : Diadem w.rise, D.Fits w.tags ∧ D.Opens ∧ D.High min
  issue (D : Diadem w.rise) : D.Fits w.tags → D.High min → ∀ op, w.Issue D op Λ

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
