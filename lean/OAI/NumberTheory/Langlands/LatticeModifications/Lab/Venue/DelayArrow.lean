module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Delay
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.BUP.Summable.BUPArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Taking fares and charges with delay
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory DG _root_.Filter Topology

variable {ι κ : Type} {M : Lab κ}

theorem exec_delay (V : Venue M) (L : Lab ι) (p : Route ι κ) :
    (V.deferCat L p).bup.Exec (fun _ => 𝟙 V.C) (V.delay L p) := by
  refine BUP.exec_roll _ _ fun X => ?_
  let Y := DMap.obj (𝟙 V.C) X
  obtain ⟨a,b,w⟩ := (V.P.price M.base).bounded Y
  exact ⟨⟨a,b,Eventually.of_forall fun _ => w⟩, ((V.deferCat L p).bid L.base 0 Y).m,
    Eventually.of_forall fun _ => le_rfl⟩

variable [BookLaw] {L : Lab ι} {p : Route ι κ} {V : Venue M} {d : ℕ}
  (v : (V.deferCat L p).Stock d)
include v

theorem quotes_delay {z} (hz : z ∈ L.ctube) :
    V.P.Quotes (V.defer L p).P (V.delay L p).obj (p z) z 1 := by
  refine Catalog.Roll.quotes ?_ v.inPrint hz (V.exec_delay L p)
  refine Catalog.Roll.of_quotes (t := fun _ => 1) one_pos ?_ ?_
  · simp only [mul_one]; exact tendsto_const_nhds
  exact Eventually.of_forall fun _ => .identity _ _

theorem Through.pull_delay {q} (h : V.Through (p L.base) q) :
    (V.delay L p).pull (V.late L p q) = q := by
  funext X
  apply tendsto_nhds_unique
    ((h.defer.summable v.inPrint).exec v.inPrint.valid (V.exec_delay L p) X)
  rw [← h.isCharge.iso (DMap.objId V.C X)]
  exact tendsto_const_nhds

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
