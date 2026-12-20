module

public import OAI.NumberTheory.RankCircuits.Flags.Hinge
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

/-!
The drop in a hinge across cone translation is paid by the drop in distance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp


open NSA Growth Arena.Pt

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable (X Y Z : V.Pt)

theorem tail_translation_le (a : g.R) :
    (X+Z).tail (Y+Z) a ≤ X.tail Y a := by
  have e : Z.tail Z 0 = 0 := le_antisymm
    ((tail_le_d ..).trans (le_of_eq (d_self _))) (tail_nonneg ..)
  simpa only [e,add_zero] using X.tail_add Y Z Z a 0

theorem tail_translation (a : g.R) :
    ((X+Z).tail (Y+Z) a - X.tail Y a)^2 ≤
      X.d Y ^ 2 - (X+Z).d (Y+Z) ^ 2 := by
  have h := (X + Z).tail_sum (Y + Z) a
  have k := X.tail_sum Y a
  rw [d_shift_sq,tr_add,tr_add] at h
  rw [d_shift_sq] at k
  cash [tail_translation_le X Y Z a, tail_translation_le Y X Z (-a)]

variable {X Y} {q : Scale} {X' Y' : V.Pt}

theorem parallel
    (x : q.Tiny (X'.d (X+Z)).val)
    (y : q.Tiny (Y'.d (Y+Z)).val)
    (m : q.Mod (X.d Y).val)
    (d : (X'.d Y').val ^ 2 =ₐ[q.v] (X.d Y).val ^ 2) (a : g.R) :
    (X'.tail Y' a).val =ₐ[q.v] (X.tail Y a).val := by

  have : (X'.d Y').val ^ 2 =ₐ[q.v] ((X + Z).d (Y + Z)).val ^ 2 := by
    unfold AlmostEq
    rw [sq_sub_sq]
    rtrop [X'.abs_d_sub_pair (X + Z) Y' (Y + Z)]
  rtrop [tail_translation X Y Z a, X'.abs_tail_sub Y' (X + Z) (Y + Z) a]

end OAI.NumberTheory.RankCircuits.Ramp
