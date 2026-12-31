module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Loop
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.LiftMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.SignTrace

/-!
# A traced sign and its debt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory DG Lab _root_.Filter Topology
open Catalog (family)

variable {I ι κ : Type} {U : UFrame I}
  {L : Lab ι} {M : Lab κ} {p : Route ι κ} {B : Catalog U M} {d : ℕ}

open Collapse
open Venue (Writer promote)

def debt (V : Venue M) (a : Writer κ) (q : V.C.Obj → ℂ) (x : V.C.Obj) :=
  q x - a (V.P.χ x)

theorem debt_isCharge {V : Venue M} (a : Writer κ) (v : V.Staffed)
    {q} (charge : IsCharge (C := V.C.triCat) q) :
    IsCharge (C := V.C.triCat) (debt V a q) := by
  intro X Y Z e
  have := v.finite
  unfold debt
  rw [charge e, v.bench.add e, map_add, add_sub_add_comm]

variable [Finite κ]

def bill (B : Catalog U M) (a : Writer κ) (y : ∀ i, (B.C i).Obj → ℂ)
    (i) : (B.C i).Obj → ℂ :=
  debt (B.A i) (promote (B.path i) a) (y i)

structure Stamp (B : Catalog U M) (a : Writer κ) (y : ∀ i, (B.C i).Obj → ℂ)
    (m : ∀ i, Mark (B.C i)) (v : κ → ℝ) : Prop where
  runs : Mark.Runs B m v
  self (i) : (m i).Self
  ink (i) : (B.A i).Ink (m i) (promote (B.path i) a) (y i)


variable {k : ℝ} {y : ∀ i, (B.C i).Obj → ℂ}
  (h : Loop L p B d) (s : Salary L p B k y)
include h s

theorem Salary.bill_isCharge (a : Writer κ) (i) :
    IsCharge (C := (B.C i).triCat) (bill B a y i) :=
  debt_isCharge _ (h.license i).toStaffed (s.charge i)

variable [BookLaw] [Price.InitialAPI]

omit [Finite κ] in
theorem Salary.debt_isCharge (a : Writer κ) :
    IsCharge (C := B.book.C.triCat) (debt B.book a (B.bup.take y)) :=
  Palm.debt_isCharge _ h.licenseB.toStaffed (s.take_through h).isCharge

theorem Salary.bill_tendsto (a : Writer κ) (X : B.bup.pre.Obj) :
    Tendsto (fun i => bill B a y i (X.1 i)) U.f
      (𝓝 (debt B.book a (B.bup.take y) (B.bup.ob X))) := by
  have t := h.stock.inPrint
  apply (((s.cash h).summable t).tendsto t.valid X).sub
  refine (t.writer (f := fun _ => a) (fun _ => tendsto_const_nhds) X).congr fun i => ?_
  rw [h.scale, one_smul]

namespace Stamp

variable {a : Writer κ} {m : ∀ i, Mark (B.C i)} {v : κ → ℝ}
  (w : Stamp B a y m v)
include w

omit s in
theorem trace : Mark.Trace B.bup m (Mark.lift B.bup m) :=
  w.runs.trace h.stock.inPrint


omit s in
theorem translates : (Mark.lift B.bup m).Translates B.book.P v :=
  (w.trace h).translates h.stock.inPrint w.runs

theorem sign : B.book.Sign (Mark.lift B.bup m) a (B.bup.take y) := by
  have t := h.stock.inPrint
  apply t.sign (w.trace h) w.runs (.of_forall w.self) ((s.cash h).summable t)
    (f := fun _ => a) (fun _ => tendsto_const_nhds)
  refine Eventually.of_forall fun i => ?_
  rw [h.scale, Complex.ofReal_one, one_smul]
  exact w.ink i

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
