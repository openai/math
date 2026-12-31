module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.WardCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
import OAI.NumberTheory.Langlands.QuotesUtil

/-! Ward subvenue. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG Lab

variable {ι : Type} {L : Lab ι} (V : Venue L) (m : Mark V.C)

def Free : Prop :=
  ∀ ⦃z⦄, z ∈ L.tube → (V.P.price z).Display (V.P.price z) m.h

namespace Free

variable {V m} (h : Free V m)

open Classical in
def wing (h : Free V m) : Venue L where
  C := V.C.full m.Ward
  P := {
    price z := if hz : z ∈ L.tube
      then (V.P.price z).restrict _ (restricts (h hz))
      else (V.P.price L.base).restrict _ (restricts (h L.base_mem))
    χ X := V.P.χ X.val }

abbrev ι' : Strict h.wing.C V.C := V.C.ι _

theorem display {z} (hz : z ∈ L.tube) :
    (h.wing.P.price z).Display (V.P.price z) h.ι'.h := by
  dsimp only [wing]
  rw [dite_eq_left hz]
  exact (restricts (h hz)).display

theorem bench {d} (v : V.P.Bench d) : h.wing.P.Bench d :=
  v.pull (fun hz => h.display hz) fun _ => rfl

theorem leg {d} (v : V.P.Bench d) :
    h.wing.Leg V L (.id _) (.id _) h.ι'.arr 1 := by
  intro z hz
  apply (Chart.Quotes.mk_iff h.ι'.enh).mpr
  apply Chart.Quotes.extend (h.bench v) v continuous_id continuous_id
    L.tube_subset_ctube L.tube_subset_ctube _ hz
  exact fun _ ht => Chart.Quotes.of_display (h.bench v) v ht ht (h.display ht)

end Free
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
