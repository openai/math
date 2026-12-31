module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Blur
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Freight
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Idlers
import OAI.NumberTheory.Langlands.LatticeModifications.Unblur
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Sled

/-! # The dimming manifest

Blur multiplies the auxiliary by the passive word *before*
amplifying. Fire recombines factors by multiplication.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {i : I}
variable {slots : Finset ℕ}

private def slice (slots : Finset ℕ) (x : Atom (M.N i) Grade) (r : Slip M i) : Entry M i :=
  ⟨(word x).onSlots slots,word x \ (word x).onSlots slots,r⟩

private theorem dim_entry (br : (p i).Bright) (Q : Plate p) (z : Entry M i)
    (x : Atom (M.N i) Grade) (ha : deg z.a = (x.blur (M.R i) slots).g)
    (hc : deg z.crowd = x.g) (d : Disjoint z.a z.b) :
    ((p i).eval.map (x.refocus (M.R i) slots)).push
      (Q.atom i (x.blur (M.R i) slots) z.receipt) = z.offer Q x hc := by
  have e : deg z.a + deg z.b = deg z.crowd := CatWords.add ⟨d,rfl⟩
  rw [swing_atom Q _ _ ha,Entry.offer,Entry.desk,market,M.mul_grade i e]
  exact swing_refocus _ br _ _ e ha hc _

private theorem dim_win (slots : Finset ℕ) (br : (p i).Bright) (Q : Plate p)
    (a : Batch M.N) (r : Receipts M (M.blur slots a))
    (hr : ∀ j, (r i j).Valid (word ((a i).term j |>.blur (M.R i) slots)))
    (h : ∀ j, deg (word ((a i).term j)) = ((a i).term j).g) :
    Manifest slots Q
      (fun j : (a i).idx => slice slots ((a i).term j) (r i j))
      (((M.unblur slots a).map p i).push (Q.claim r i)) := by
  let z (j) := slice slots ((a i).term j) (r i j)
  have ha j : deg (z j).a = (((a i).term j).blur (M.R i) slots).g :=
    Atom.blur_deg _ _ _ (h j)
  have e j : deg (z j).crowd = ((a i).term j).g := by
    have c : (z j).crowd = word ((a i).term j) :=
      Finset.union_sdiff_of_subset (Finset.filter_subset ..)
    rw [c]
    exact h j
  refine ⟨fun j => ⟨⟨fun _ k => (Finset.mem_filter.mp k).2, ?_⟩, ?_⟩, e, ?_⟩
  · intro t k hit
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp k
    exact n (Finset.mem_filter.mpr ⟨m,hit⟩)
  · have t := hr j
    rw [word_of (ha j)] at t
    exact t
  · let b := (a i).blur (M.R i) slots
    change ((p i).eye.map (M.fire i ((a i).unblur _ _ slots))).push (Q.packet i b _) = _
    rw [M.fire_unblur, Bench.Eye.map_passive, Plate.packet, push_sup]
    refine Finset.sup_congr rfl (fun j _ => ?_)
    have k : M.into i b j ≫ₐ M.refocus i (a i) slots =
        ((a i).term j).refocus (M.R i) slots ≫ₐ M.into i (a i) j :=
      bipro.incl_map (fun j => ((a i).term j).refocus (M.R i) slots) j
    rw [←Mor.seq_push, ←AF.map_seq, k, AF.map_seq, Mor.seq_push]
    exact congrArg _ (dim_entry br Q (z j) _ (ha j) (e j) Finset.disjoint_sdiff)

public theorem Single.dim {s : PIT.Station I} {w : Qty} {P Q : Plate p} {a : Batch M.N}
    (paid : Single s w slots P Q) (stock : Stock s p slots)
    (h : Swarm s w a) (reg : ∀ᶠ i in s.U.f, (a.use i).Regular) :
    (M.unblur slots a).Sends s Q P ∧ (M.unblur slots a).Fills s Q P := by
  have both (u : Receipts M (M.blur slots a)) (v : Receipts M a)
      (hu : Receipts.Valid s.U u) (hv : Receipts.Valid s.U v) :
      Matches s p (P.claim v) (fun i => ((M.unblur slots a).map p i).push (Q.claim u i)) := by
    refine paid.freight (z := fun i j => slice slots ((a i).term j) (u i j))
      stock h reg hv ?_
    filter_upwards [hu,h.cleanBox] with i k c
    exact dim_win slots (stock.aboard.full i).bright Q a u k c
  exact ⟨fun u v x y => (both u v x y).2,fun u v x y => (both u v x y).1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
