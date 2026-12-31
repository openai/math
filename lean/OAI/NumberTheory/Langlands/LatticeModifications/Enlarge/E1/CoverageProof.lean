module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Coverage
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Change
import OAI.NumberTheory.Langlands.LatticeModifications.Pricing
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Credit
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Arrival.Rewound

/-!
# Strict studio E1 comparison
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

open _root_.CategoryTheory DG
open scoped Ac

set_option autoImplicit false

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Bonus Emission PIT Supply FullTest Probe Lab

/-- Exact dependency on change of mint. -/
@[expose] public def ChangeSupply [Db.Law] : Prop :=
  ∀ {H : Heart} (y : H.coin.Tails) {Z : Mint H}, Z.Good 1 → Nonempty (Change y Z)

section

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}] [Db.Law] {P : Port K T}
variable {π : (I → Tokens) → Prop} {s : ℕ → ℕ}
variable {m : Seal.Mode} {e : P.Extension} {z : P.Sibling m e}
variable {st : Stamp (studio P π)} {p : Posted st (orthant P.F) m (P.A.sec m) z.seeds}
variable {σ : Type} [Finite σ] {d : σ → ℕ} {r : Coax.Rule P d} {v : Stencil σ P.F}

public theorem strict [CanvasLaw]
    {b} (valid : P.bill.studio.Valid P.F.cone b) (ce : e.Certified)
    (x : (gauge P.bill.studio P.F.cone m).Ready)
    (a : Arrival (P.F.degrees s) p)
    (changeCoin : ChangeSupply)
    (h : Coax.Receipt P π s r) (k : r.Calibrated P.bill.edict v) :
    Strict x a h k := by
  obtain ⟨w⟩ := valid.sightline m a.endpoint.good
  obtain ⟨s⟩ := changeCoin x.tails a.endpoint.good
  obtain ⟨c⟩ := credit a.endpoint valid x w s
  obtain ⟨i, n, q⟩ := h.agrees a.endpoint.good ce a.back w
  refine ⟨⟨(fun t => c.read (a.ahead (i t))), ?_⟩, ?_⟩
  · intro t u f X
    let l := k.pencil.f.map f
    let o := (h.issue k).f.map f
    exact c.beam (a.ahead (i t)) (a.ahead (i u)) l o X
      (a.ahead_arrow (h := ((P.bill.studio.sight P.F.cone m a.endpoint.Y).obj X).map l)
        (i t) (i u) o X (n f X))
  · intro d t l
    rw [a.read_frame]
    exact c.pin (a.ahead (i t)) (P.key d) l (a.there.iso d ((h.issue k).f.obj t) l).hom
      ((a.ahead_back (i t) d l).trans (q d t l))

end

open Pair Tramline Illum Exchange.Borealis

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {spool : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : Qty → Prop}

public theorem coverage_of_change
    [CanvasLaw] [Test.RFLaw] (cash : ChangeSupply)
    (x : Bare spool F m c wide) {n}
    (v : (port x).bill.studio.Valid F.cone n) : Coverage x := by
  intro π s e z st p b ce t a k g h
  obtain ⟨r, f⟩ := strict (P := port x) v ce x.focus.ready a cash h.coax g.t.calibr
  exact ⟨⟨h.savor t, r, f⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
