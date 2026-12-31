module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.QuietBook
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# From tickets to quiet derivatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab _root_.Filter

namespace Scene

variable {σ ν κ : Type} [Finite σ] {m : Seal.Mode} [BookLaw]

/-- Pull silence back along a ticket, using the derivative comparison
at the deferred venue. In particular no admissibility is needed for
the charged position. -/
theorem Sold.silent [Finite κ] {L : Lab σ} {M : Lab κ}
    {p : Route σ κ} {A : Scene L} {V : Venue M} {g}
    (s : A.Sold m V p g) (w : (A.sec m).Staffed) (v : V.License L p)
    {u} (h : V.P.Silent (p.vec u)) : (A.sec m).P.Silent u := by
  have q := v.stock.inPrint.silent (v := u) tendsto_const_nhds
    (.of_forall fun _i _ => h)
  obtain ⟨_,_,t⟩ := s
  have e := Route.enters_id L
  have a := (Points.iff_at w.bench v.staffed.bench e).mpr t
  exact Chart.Quiet.pull (p := .id σ) q w.bench v.staffed.bench e.toSafe
    (fun _ hz => a.quotes (L.tube_subset_ctube hz))

namespace Passbook.Valid

open Wall

variable {R : Roster} {S : Shape R} {Q : Counter S σ}
  {A : Scene (orthant σ)} {P : A.Passbook Q.dir}
  {dim : ℕ} (p : P.Valid m dim) (w : (A.sec m).Staffed)
include p w

/-- If the kernel condition is realized by a width whose horizontal
line on the special fibre vanishes, the till reads zero derivative:
use support calculus at the top, since the line is desk-trivial even
there. -/
theorem silent (u) (h : Q.L u = 0) : (A.sec m).P.Silent u := by
  apply p.sold.silent w p.license
  intro X
  refine p.valid.register.laws.line ?_ X (p.valid.register.top _)
  change Q.desk.trivialOn _ _
  rw [Counter.desk_trivial, Counter.dir_old_vec, Q.H_hor, h]
  intro _ _ _ a _ _
  exact map_zero _

theorem nominal {f : (σ → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (h : ∀ u, f u = 0 → Q.L u = 0) : (A.sec m).P.Nominal f :=
  fun _ e => p.silent w _ (h _ e)

end Passbook.Valid
end Scene

end OAI.NumberTheory.Langlands.LatticeModifications
