module

public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Reassembling period endomorphisms
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Wires
open scoped Ac

variable {N C : Ac} [Abel C] [Depths C] [Measured C] {W : Wires N C} {X Y Z : N} {t : ℝ}

lemma Delay.before {f : W.Mat Y Z} (h : W.Delay f t) (g : W.Mat X Y) :
    W.Delay (g ≫ₐ f) t := by
  unfold Delay at *
  rw [coeff_seq, h, Mor.seq_zero]

lemma Delay.after {f : W.Mat X Y} (h : W.Delay f t) (g : W.Mat Y Z) :
    W.Delay (f ≫ₐ g) t := by
  unfold Delay at *
  rw [coeff_seq, h, Mor.zero_seq]

/-- Reassembled period endomorphisms. -/
lemma period_split [W.Rich] {ι : Type*} [Fintype ι] {a : ι → N}
    (u : ∀ i, W.Mat (a i) X) (p : ∀ i, W.Mat X (a i))
    (e : ∑ i, p i ≫ₐ u i = aid _) {f : W.Mat X X}
    (h : ∀ i, ∃ g : W.Mat (a i) (a i), W.Period g t ∧ u i ≫ₐ f = g ≫ₐ u i) : W.Period f t := by
  choose g hg sq using h
  obtain ⟨q,hq⟩ := W.exists_period X t
  refine ⟨rfl, ?_, ?_⟩
  · have hk (i) : ∃ k : W.Mat (a i) X, k ≫ₐ q = u i ≫ₐ f := by
      rw [sq]
      exact hq.factor ((hg i).delay.after _)
    choose k hk using hk
    have kq : (∑ i, p i ≫ₐ k i) ≫ₐ q = f := calc
      _ = (∑ i, p i ≫ₐ u i) ≫ₐ f := by simp_rw [Mor.sum_seq, Mor.seq_assoc, hk]
      _ = _ := by rw [e,Mor.aid_seq]
    rw [← kq]
    exact hq.delay.before _
  · have hk (i) : ∃ k : W.Mat X (a i), k ≫ₐ g i = q ≫ₐ p i :=
      (hg i).factor (hq.delay.after _)
    choose k hk using hk
    have kf : (∑ i, k i ≫ₐ u i) ≫ₐ f = q := calc
      _ = q ≫ₐ (∑ i, p i ≫ₐ u i) := by
        rw [Mor.sum_seq, Mor.seq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Mor.seq_assoc, sq, ← Mor.seq_assoc, hk, Mor.seq_assoc]
      _ = _ := by rw [e,Mor.seq_aid]
    intro d
    refine (hq.reaches d).trans ?_
    rw [← kf,coeff_seq]
    exact Mor.range_seq_le _ _

end Wires
end OAI.NumberTheory.Langlands
