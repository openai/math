module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Vanishing and residue rings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse

def residue (P : Desk) (r : List P.E) := Ideal.Quotient.mk (P.nullIdeal r)

variable {P : Desk} {r : List P.E} {a b c : P.Poly} {d e : P.E} {s : P.Script}

lemma residue_eq : residue P r a = residue P r b ↔ P.ZeroOn r (a - b) :=
  Ideal.Quotient.eq

lemma residue_zero : residue P r a = 0 ↔ P.ZeroOn r a :=
  Ideal.Quotient.eq_zero_iff_mem

lemma restrict_support (h : P.ZeroOn [d] a) (he : e ∈ r) (i : Dom e d) :
    P.ZeroOn r a :=
  h.mono (by simpa only [List.mem_singleton,forall_eq] using
    (show ∃ e ∈ r, Dom e d from ⟨e,he,i⟩))

lemma restrict_top (h : P.ZeroOn [P.top] a) (hr : r ≠ []) : P.ZeroOn r a :=
  let ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hr
  restrict_support h he (P.dom_top e)

lemma narrow (h : P.Formula s [d] a) (i : Dom e d) :
    P.Formula s [e] a :=
  h.mono (by simpa using i)

lemma shift (h : P.Formula s r a) (i : P.ZeroOn r (a - b)) :
    P.Formula s r b :=
  fun _ _ g => (h g).trans (i.cons _)

lemma shift_top (h : P.Formula s [d] a) (i : P.ZeroOn [P.top] (a - b)) :
    P.Formula s [d] b :=
  shift h (restrict_top i (by simp))

lemma blend_on {t w : P.Script} (l : List P.E) (cover : Dom P.top l.sum)
    (local_form : ∀ d ∈ l, ∃ a b c, P.Formula s [d] a ∧ P.Formula t [d] b ∧
      P.Formula w [d] c ∧ P.ZeroOn [d] (a - (b + c))) :
    P.Blend s t 1 w := by
  intro x y z a b c i j k
  rw [one_smul]
  refine .byCover l ⟨x,by simp,(P.dom_top x).trans cover⟩ fun d hd => ?_
  obtain ⟨a',b',c',u,v,w,h⟩ := local_form d hd
  refine ((u i).larger (by simp)).trans ((h.larger (by simp)).trans ?_)
  rw [add_sub_add_comm]
  exact ((v j).symm.larger (by simp)).add ((w k).symm.larger (by simp))

end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
