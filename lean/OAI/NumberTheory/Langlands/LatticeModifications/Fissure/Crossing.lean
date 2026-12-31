module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Mercy
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
import OAI.NumberTheory.Langlands.OrientKnot

/-! # Crossing identifies wire values -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter

variable {I : Type} {M : Machine I}
variable {p : Lamps M} {s : PIT.Station I} {w : Qty} {slots : Finset ℕ}
variable {a b : Batch M.N} {rev : Bool}

theorem Crossing.fresh (h : Crossing s w slots a b rev) :
    Fresh s.U a b :=
  h.alloc.mono fun _ q => q.disjoint

theorem Crossing.mix_iso (h : Crossing s w slots a b rev) (stock : Stock s p slots) :
    ∀ᶠ i in s.U.f, (mix M a b rev i).IsIso := by
  cases rev with
  | false =>
    filter_upwards [h.alloc, h.clean, h.other, h.clean.cat h.other h.fresh,
      h.swarm.allowed.valid, stock.split] with i e x y g v q
    refine M.mult_isIso_of_knot i (a i) (b i) fun j k => ?_
    refine M.knot_iso_split i _ _ (x j) (y k) (g j k).2.1 ?_
    apply q _ _ (e.mono (a.subset_use i j) (b.subset_use i k))
    rw [← (g j k).2.2]
    exact ((a.mul b).subset_use i _).trans v
  | true =>
    have hf : Fresh s.U b a := h.alloc.mono fun _ q => q.disjoint.symm
    filter_upwards [h.alloc, h.clean, h.other, h.other.cat h.clean hf,
      h.swarm.allowed.valid, stock.split] with i e x y g v q
    refine (tBraid ..).hom_isIso.seq (M.mult_isIso_of_knot i (b i) (a i) fun k j => ?_)
    refine M.knot_iso_split i _ _ (y k) (x j) (g k j).2.1 ?_
    refine M.swap_book_iso i (g k j).2.1.symm ?_
    apply q _ _ (e.mono (a.subset_use i j) (b.subset_use i k))
    rw [Finset.union_comm, ← (g k j).2.2]
    exact ((b.mul a).subset_use i _).trans v

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
