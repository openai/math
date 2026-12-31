module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Sending books along width-related maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Widen

open CategoryTheory DG Lab Catalog Filter Topology

variable {I ι : Type} {U : UFrame I} {L : Lab ι}
    {A B : I → Venue L} {f : ∀ i, (A i).C ⟶ (B i).C}
    {r : I → ℝ} {s : ℝ} {a b : ℕ}

lemma send_id [Price.InitialAPI] [BookLaw]
    (ha : (family U A).Stock a) (hb : (family U B).Stock b)
    (p : ∀ᶠ i in U.f, (A i).Passport (B i) (.id _) (r i) (f i))
    (t : Tendsto r U.f (𝓝 s)) (hs : 0 < s) :
    let F := (family U A).bup.send (family U B).bup id f
    (family U A).bup.Via (family U B).bup id f F ∧
    (family U A).book.Passport (family U B).book (.id _) s F := by
  have sf {z} (hz : z ∈ L.ctube) : (family U A).Send (family U B) id f z z s := by
    apply Send.of_quotes tendsto_id hs t (t := r)
    · exact Eventually.of_forall fun i => mul_comm _ _
    · filter_upwards [p] with i hi
      change (A i).P.Quotes (B i).P (f i).obj ((Route.id _) z) ((Route.id _) z) (r i)
      simpa using hi.quotes hz
  have band : (family U A).SendBand (family U B) id f := by
    apply SendBand.of_sends tendsto_id (c := 0)
    filter_upwards [p, ha.lot, hb.lot] with i h hi ki
    exact (h.shows hi.bench ki.bench L.base_mem
      (by simpa using! Chart.Redeems.self (Q := (B i).P) L.base_mem)).sends
  have hz := L.tube_subset_ctube L.base_mem
  have v := (sf hz).via ha.inPrint hb.inPrint hz L.base_mem band
  refine ⟨v, (Route.enters_id L).toSafe, fun {z} h => ?_⟩
  simpa using! (sf h).quotes ha.inPrint hb.inPrint h h v

end OAI.NumberTheory.Langlands.LatticeModifications.Widen
