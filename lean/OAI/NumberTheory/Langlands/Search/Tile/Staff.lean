module

public import OAI.NumberTheory.Langlands.Search.Tile.Block

/-!
# Staff an axis

Turn orders into a search kit, given repetition bounds and admissible
stamp representations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {g n k : ℕ} {a : Ax g} {c : ℝ}

namespace Stamp

/-- An early-height stamp lying between central columns for every bin. -/
structure Portable (s : Stamp g n a) : Prop extends s.OK where
  early : s.height ≤ chunk g n
  left (b : Bin n) : coreLeft a b ≤ s.left
  end_le (b : Bin n) : s.right ≤ coreRight a b

lemma Portable.core {s : Stamp g n a} (h : s.Portable) (b) {u} (hu : u ∈ s.squares) :
    u.1 ∈ core a b := by
  rw [mem_squares] at hu
  exact mem_strip.mpr ⟨(h.left b).trans hu.1.1, hu.1.2.trans_le (h.end_le b)⟩

def erase (s : Stamp g n a) : Stamp g n a := { s with height := 0 }

lemma Portable.erase {s : Stamp g n a} (h : s.Portable) : s.erase.Portable :=
  ⟨⟨h.lt,h.right,Nat.zero_le _⟩,Nat.zero_le _,h.left,h.end_le⟩

end Stamp

namespace Shape

def Local (r : Shape) (z : Zoom g n a) := ∃ s : Stamp g n a, s.Portable ∧ z.shape s = r

variable {z : Zoom g n a} {r : Shape}

lemma Local.erase (h : r.Local z) : r.erase.Local z := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s.erase, hs.erase, by simp [Zoom.shape,Stamp.erase,Shape.erase]⟩

lemma Local.repeatAt (h : r.Local z) (k) (o : Pos g n) : (r.repeatAt k a o).Local z := by
  unfold Shape.repeatAt
  split
  · exact h
  · exact h.erase

@[simp] lemma erase_charge (r : Shape) (n) (a : Ax g) : r.erase.charge n a = 0 := by
  simp [charge,erase,Geo.charge]

namespace Staffed
variable (h : r.Staffed n k a)
include h

lemma sum (f : Shape → ℝ) (hf : f r.erase = 0) :
    ∑ o : Pos g n, f (r.repeatAt k a o) = r.count n k a * f r := by
  calc
    _ = ∑ o : Pos g n, mask (o ∈ strip _ 0 (r.count n k a)) * f r :=
      Finset.sum_congr rfl fun o _ => by
        simp only [repeatAt, mem_strip, Nat.zero_le, true_and, mask_mul]
        split <;> simp [hf]
    _ = _ := by rw [sum_mask, Finset.sum_const, strip_card h.seats, Nat.sub_zero,
      nsmul_eq_mul]

lemma block_charge : ∑ o : Pos g n, (r.repeatAt k a o).charge n a ≤ hi k :=
  (h.sum (fun s => s.charge n a) (erase_charge ..)).trans_le h.charge

lemma block_spend :
    strata n * ∑ o : Pos g n, (r.repeatAt k a o).area ∈ Set.Icc (lo k) (hi k) := by
  rw [h.sum _ (erase_area ..)]
  exact h.spend

end Staffed
end Shape

variable {z : Zoom g n a}

lemma Roster.cap {R : Roster k} {P : Panel g n k a} (run : R.Runs z P)
    (hz : z.Ample c k) (staff : ∀ i, (R.order i).Staffed n k a) :
    ∑ o, (z.shape (P.atPort o)).charge n a ≤ 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Panel.atPort, run _]
  calc
    _ ≤ hi k + ∑ _i : Fin (k+1), hi k :=
      add_le_add ((hz.small Stamp.full_ok).trans (reserve_le k))
        (Finset.sum_le_sum fun i _ => (staff i).block_charge)
    _ = 1 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one,hi]
      field_simp
      ring

lemma Kit.swath_of_portable (K : Kit g n k a)
    (h : ∀ q d, ((K.panel q).stamp d).Portable)
    (s : Win g n) {x d} (hx : K.Mark d s.1 x) : Swath s x := by
  apply core_subset s
  cases a using Fin.cases with
  | zero => exact (h _ _).core _ hx.2
  | succ i => exact (hx.1 0 (Nat.zero_lt_succ _)).2

lemma Orders.staff {R : Orders g n k} (hz : z.Ample c k)
    (staff : ∀ i q, (R i q).Staffed n k a ∧ (R i q).Local z) :
    ∃ K : Kit g n k a, K.zoom = z ∧ K.OK c ∧ K.Flush ∧ R.Runs K := by
  have here (q) (d : Dock g n k) : ((R.list q).seat a d).Local z :=
    (staff _ _).2.repeatAt k _
  choose s hs he using here
  let K : Kit g n k a := ⟨z,fun q => ⟨s q⟩⟩
  have run (q) : (R.list q).Runs z (K.panel q) := he q
  refine ⟨K,rfl,⟨hz.toOK,fun q => ?_,K.swath_of_portable hs⟩,?_,run⟩
  · exact ⟨fun _ => (hs q _).toOK, fun _ => (hs q _).early,
      Roster.cap (run q) hz (fun i => (staff i q).1)⟩
  · intro q i
    simp only [Panel.spend, show K.zoom = z from rfl, run q _]
    exact (staff i q).1.block_spend

end OAI.NumberTheory.Langlands.Search.Tile
