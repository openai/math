module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.League
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Free.WardVenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.LiftMark
import OAI.NumberTheory.Langlands.LatticeModifications.LeagueCong
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.WardShift
import OAI.NumberTheory.Langlands.BookUtil

/-! # Payroll respects congruence on the scalar ward -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open CategoryTheory _root_.Filter Collapse DG Lab

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type} (U : UFrame I)
    (T : I → Till d)

def arrow (e : d.desk.E) : Mark (merger U T).C :=
  Mark.lift (hall U T).bup fun i => (T i).mark e

namespace League

variable {U T} {dim : ℕ} (v : League U T dim)
    [BookLaw] [Price.InitialAPI]
include v

theorem lift (e) : Lift U T e (arrow U T e) :=
  (v.runs e).trace v.crew.stock.inPrint

omit [Price.InitialAPI] in
theorem free {e m} (p : Lift U T e m)
    (z : ∀ᶠ i in U.f, ∀ X, Nonempty (X ≅ ((T i).mark e).obj X)) :
    Mark.Free (merger U T) m := by
  have r : Mark.Runs (hall U T) (fun i => (T i).mark e) 0 := by
    filter_upwards [z] with i g
    intro w _
    refine ⟨one_pos, fun X => ?_⟩
    rw [one_smul,map_zero,map_zero,sub_zero]
    exact ((T i).home.P.fare_iso _ (g X).some).symm
  intro w hw
  have b := v.crew.stock.inPrint
  simpa using (Mark.Trace.translates b p r).display b.bench hw

theorem ward_eq {m} (p : Lift U T d.desk.top m) {s t} (h : d.Eligible s)
    (k : d.Eligible t) (c : d.desk.Cong s t) {X : (merger U T).C.Obj}
    (w : m.Ward X) :
    payroll U T s X = payroll U T t X := by
  classical
  let a := Function.update (arrow U T) d.desk.top m
  have f (e) : Lift U T e (a e) := by
    by_cases l : e = d.desk.top
    · simpa [a,l]
    · simpa [a,l] using v.lift e
  have b := v.crew.stock.inPrint
  have r : Mark.Adds a := by
    refine Mark.Trace.adds ?_ b.valid f (v.valid.mono fun _ q => q.law.add)
    let := b.valid.pre_stable
    exact ⟨this,(hall U T).bup.q.exact,fun x j => b.valid.verdier.isZero_iff.mpr (b.thin x j)⟩
  exact v.payroll_cong h k c fun e =>
    r.diff_zero (d.desk.dom_top e) (by simpa [a]) b.bench (v.moves (f e))

end League
end OAI.NumberTheory.Langlands.LatticeModifications.Till
