module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Scalar tape rank facts
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid

open Langlands

open Langlands.ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {U : Set Nat.Primes}
  {L : ℝ} {t : SlotScalar R L} (ht : t.Valid P U) {B C : Box L}

include ht

theorem rk_top : rk (⊤ : t.base.Cut) = t.mult * t.width :=
  (Sb.rk_top _).trans ht.rank

theorem rk_slot (h : B.mass ≤ t.width) : rk (t.slot B) = t.mult * B.mass :=
  ht.slot_rank h

theorem sum_rank {s} (hs : Family t.width s) (hm : (∑ B ∈ s, B.mass) = t.width) :
    (∑ B ∈ s, rk (t.slot B)) = rk (⊤ : t.base.Cut) := by
  rw [ht.rk_top, ← hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hb => ht.rk_slot (hs.fit hb)

theorem family_top {s} (hs : Family t.width s) (hm : (∑ B ∈ s, B.mass) = t.width) :
    s.sup t.slot = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [(ht.indep hs).rk_sup (Sb.rk_bot _), ht.sum_rank hs hm]


theorem apart_disjoint (h : Apart B C) (hm : B.mass + C.mass ≤ t.width) :
    Disjoint (t.slot B) (t.slot C) := by
  classical
  exact (Finset.supIndep_pair h.ne).mp (ht.indep (h.family hm))

theorem partners_disjoint (h : Partners t.width B C) : Disjoint (t.slot B) (t.slot C) :=
  ht.apart_disjoint h.1 h.2.le

theorem partners_top (h : Partners t.width B C) : t.slot B ⊔ t.slot C = ⊤ := by
  classical
  simpa only [Finset.sup_insert, Finset.sup_singleton] using
    ht.family_top (h.1.family h.2.le) (by rw [Finset.sum_pair h.1.ne]; exact h.2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid
