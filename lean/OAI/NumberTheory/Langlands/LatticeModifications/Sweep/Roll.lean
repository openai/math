module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Core
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Shifting on track
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

section
variable {C : TriCat.{0}} (P : Price C) (p : ℝ) (A : C)

lemma mass_shift (i : ℤ) :
    P.mass (C.shift A i) = P.mass A := by
  refine TriCat.shift_ind
    (p := fun i => P.mass (C.shift A i) = P.mass A)
    (by simp) ?_ i
  intro j
  rw [P.mass_susp (C.susp_shift A j)]

lemma high_shift (i : ℤ) :
    P.High (p+i) (C.shift A i) ↔ P.High p A := by
  refine TriCat.shift_ind
    (p := fun i => P.High (p+i) (C.shift A i) ↔ P.High p A)
    (by simp) ?_ i
  intro j
  rw [Int.cast_add, Int.cast_one, ← add_assoc, P.high_susp (C.susp_shift A j)]

lemma low_shift (i : ℤ) :
    P.Low (p+i) (C.shift A i) ↔ P.Low p A := by
  refine TriCat.shift_ind
    (p := fun i => P.Low (p+i) (C.shift A i) ↔ P.Low p A)
    (by simp) ?_ i
  intro j
  rw [Int.cast_add, Int.cast_one, ← add_assoc, P.low_susp (C.susp_shift A j)]

lemma tail_shift (i : ℤ) :
    P.mass (P.lower (p+i) (C.shift A i)) = P.mass (P.lower p A) := by
  refine TriCat.shift_ind
    (p := fun i => P.mass (P.lower (p+i) (C.shift A i)) = P.mass (P.lower p A))
    (by simp) ?_ i
  intro j
  rw [Int.cast_add, Int.cast_one, ← add_assoc,
    P.mass_susp (P.lower_susp (C.susp_shift A j) _)]

lemma ge_shift (i : ℤ) : P.Ge (p+i) (C.shift A i) ↔ P.Ge p A := by
  constructor
  · intro h q l; exact (high_shift ..).mp (h (add_lt_add_left l _))
  · intro h q l
    rw [← sub_add_cancel q (i:ℝ), high_shift]
    exact h (by linarith)

end

variable {X : RatSlot}

def Port.Roll (p : Port X) : Prop :=
  ∀ {n e h v}, p.covers n e h v → ∀ i, p.covers n e h (X.Act.shift v i)


lemma OnTrack.shift {G : Grid} {p : Port X} {n k e h v}
    (t : OnTrack G p n k e h v)
    (r : p.Roll) (i : ℤ) :
    OnTrack G p n (k-i) e h (X.Act.shift v i) := by
  have c : cutoff (k-i) = cutoff k + i := by unfold cutoff; push_cast; ring
  exact {
    e_nonneg := t.e_nonneg
    h_nonneg := t.h_nonneg
    covers := r t.covers i
    mass_le := by rw [mass_shift]; exact t.mass_le
    tail := by rw [c, tail_shift]; exact t.tail
    gap_tail := by rw [c, tail_shift]; exact t.gap_tail
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
