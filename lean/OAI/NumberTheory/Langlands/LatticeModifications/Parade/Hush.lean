module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.League
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Nominal
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.QuietBook
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue

/-!
# Quiet at a desk trivial direction

At a valid Till or their merger, also the passbook venue when
horizontal. Statements for arbitrary desk-trivial-at-top
directions, useful after shipping them through a leg.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Lab Wall

variable {σ : Type} {L : Lab σ} {d : Direction L} {dim : ℕ} {w : d.desk.ι → ℝ}

theorem silent_till {T : Till d} (v : T.Valid dim) (h : d.desk.trivialOn d.desk.top w) :
    T.home.P.Silent w := by
  intro X
  exact v.register.laws.line h X (v.register.top X)

variable [BookLaw]

theorem silent_book [Finite σ] {A : Scene L} {m : Seal.Mode} {P : A.Passbook d}
    (p : P.Valid m dim) (b : (A.sec m).Staffed) {u}
    (h : d.desk.trivialOn d.desk.top (d.old.vec u)) :
    (A.sec m).P.Silent u :=
  p.sold.silent b p.license (silent_till p.valid h)

theorem silent_merger {I : Type} {U : UFrame I} {T : I → Till d}
    (v : Till.League U T dim) (h : d.desk.trivialOn d.desk.top w) :
    (Till.merger U T).P.Silent w :=
  v.crew.stock.inPrint.silent tendsto_const_nhds
    (v.valid.mono fun _ t _ => silent_till t h)

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
