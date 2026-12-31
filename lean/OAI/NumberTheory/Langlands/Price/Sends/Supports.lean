module

public import OAI.NumberTheory.Langlands.Price.Mass
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Supporting estimates for `D` and `r`

Whenever an exact functor sends within one turn, the target imaginary part
on the source upper truncation bounds target `D` from below.
-/

public section

namespace OAI.NumberTheory.Langlands.Price.Sends

open CategoryTheory

variable {C E : TriCat} {P : Price C} {Q : Price E} {F : C ⥤ E} {d : ℝ}

lemma turnIm_le_D (h : P.Sends Q F d) (hd : d ≤ 1) (hf : TriCat.Exact F)
    (p : ℝ) (X : C) :
    turnIm p (Q.Z (F.obj (P.upper p X))) ≤ Q.D p (F.obj X) := by
  refine Q.turnIm_le_D_of_ext ((P.cut p X).ext.map hf) ?_ ?_
  · intro _ l
    exact h.ge (P.high_ge (P.upper_high _ _)) (by linarith)
  · exact Q.low_mono (h.low (P.lower_low _ _)) (by linarith)

lemma turnIm_le_r (h : P.Sends Q F d) (hd : d ≤ 1) (hf : TriCat.Exact F)
    (p : ℝ) (X : C) :
    turnIm p (Q.Z (F.obj (P.piece p (p+1) X))) ≤ Q.r p (F.obj X) := by
  rw [Q.r_eq]
  apply le_trans _ (add_le_add (h.turnIm_le_D hd hf p X) (h.turnIm_le_D hd hf (p+1) X))
  rw [turnIm_add_one, Q.add ((P.cut_upper (a := p) (b := p+1) (by linarith) X).ext.map hf),
    turnIm_add]
  linarith

lemma r_le (h : P.Sends Q F d) (hd : d ≤ 1) (hf : TriCat.Exact F)
    (hz : ∀ X, Q.Z (F.obj X) = P.Z X) (p : ℝ) (X : C) :
    P.r p X ≤ Q.r p (F.obj X) := by
  have t := h.turnIm_le_r hd hf p X
  rw [hz] at t
  exact t

lemma mass_le (h : P.Sends Q F d) (hd : d ≤ 1) (hf : TriCat.Exact F)
    (hz : ∀ X, Q.Z (F.obj X) = P.Z X) (X : C) :
    P.mass X ≤ Q.mass (F.obj X) :=
  P.mass_le_of_r_le (fun p => h.r_le hd hf hz p X)

end OAI.NumberTheory.Langlands.Price.Sends
