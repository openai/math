module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Roll
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Shifting fees and debits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open scoped ZeroObject

variable {X : RatSlot} {g : X.Act → ℝ} {K : ℝ}

lemma StableFee.susp (t : StableFee g K)
    {A B : X.Act} (h : X.Act.susp A B) : g B = g A := by
  have z : g 0 = 0 := le_antisymm (by simpa using t.mass 0) (t.nonneg _)
  linarith [t.cone h.ext, (abs_le.mp (t.diff h.ext)).2]

lemma StableFee.shift (t : StableFee g K)
    (A : X.Act) (i : ℤ) : g (X.Act.shift A i) = g A :=
  TriCat.shift_ind (p := fun i => g (X.Act.shift A i) = g A)
    (by simp) (fun j => by rw [t.susp (X.Act.susp_shift A j)]) i

variable {q : Tests X}

lemma Debit.shift {n e h A} (d : Debit q n e h A)
    (t : q.Trusted K)
    (i : ℤ) : Debit q n e h (X.Act.shift A i) := by
  induction d with
  | @narrow _ _ _ p slim m all =>
    refine .narrow (p := p+i) ⟨?_,?_⟩ ?_ ?_
    · rw [add_sub_right_comm, ge_shift]; exact slim.1
    · rw [add_right_comm, low_shift]; exact slim.2
    · rw [mass_shift]; exact m
    · intro η g h y; rw [(t h y).shift]; exact all _ _ h y
  | cone e _ _ a b => exact .cone (e.shift i) a b
  | mono _ l r d => exact d.mono l r
  | iso _ j d => exact d.iso (TriCat.shift_iso j i).some


lemma Tests.Trusted.roll (t : q.Trusted K) : q.port.Roll :=
  fun d i => Debit.shift d t i

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
