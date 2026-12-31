module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.SignTrace
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg

/-!
# Late signatures
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Collapse

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {W : Venue M}
    [BookLaw] [Price.InitialAPI] [Finite ι]

theorem License.sign {p : Route ι κ} (w : W.License L p)
    {y} (h : W.Through (p L.base) y)
    {n : Mark W.C} {m : Mark (W.defer L p).C}
    (e : Mark.Trace (W.deferCat L p).bup (fun _ => n) m)
    {v} (r : n.Translates W.P (p.vec v)) (s : n.Self)
    {a} (b : W.Ink n (promote p a) y) :
    (W.defer L p).Sign m a (W.late L p y) := by
  refine w.stock.inPrint.sign e (v := v) (.of_forall fun _ => r)
    (.of_forall fun _ => s) (h.defer.summable w.stock.inPrint)
    (f := fun _ => a) (fun _ => tendsto_const_nhds) (.of_forall fun _ => ?_)
  change W.Ink n (((1 : ℝ):ℂ) • promote p a) y
  simpa using b

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
