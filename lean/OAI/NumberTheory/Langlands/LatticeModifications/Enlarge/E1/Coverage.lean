module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Pour
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Profit

/-!
# Pours coverage criterion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

set_option autoImplicit false

open _root_.CategoryTheory DG
open scoped Ac

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Pair Probe Tramline Illum Exchange.Borealis PIT Supply FullTest Lab

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {spool : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : Qty → Prop}

open Licence

/-- Pours after any approved enlargement. -/
def Coverage (x : Bare spool F m c wide) : Prop :=
  ∀ {π : (I → Tokens) → Prop} {s : ℕ → ℕ} {e : (port x).Extension} {z : (port x).Sibling c e}
    {st : Stamp (studio (port x) π)} (p : Posted st (orthant F) c x.O.venue z.seeds)
    {b : ℕ},
    e.Certified →
    Profit (F.degrees s) st.studio b c (st.address (orthant F) c)
      ((st.studio.stage (orthant F)).gen c) →
    Pours x π s p

variable {x : Bare spool F m c wide}
variable {e : (port x).Extension} {z : (port x).Sibling c e}
variable {π : (I → Tokens) → Prop} {s : ℕ → ℕ}
variable {st : Stamp (studio (port x) π)} {p : Posted st (orthant F) c x.O.venue z.seeds}
variable {a : Arrival (F.degrees s) p} {k : ℕ} {g : Boarding x k}

/-- Choose your comparison simultaneous across pencils. -/
abbrev Fleet.pour (t : Fleet (P := port x) x.focus.ready a)
    (hp : Pours x π s p) (h : Applicable a g) : Pour h where
  toSavor := (hp a g h).some.toSavor
  reading := t.compare h.coax g.t.calibr
  frame i u := t.frame i (joint h.coax.toPrint u)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
