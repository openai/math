module

public import OAI.NumberTheory.Langlands.OC.Stamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorBasic

/-!
Supplements to the ordinary-coordinates dictionary.
-/

public section

namespace OAI.NumberTheory.Langlands.OC

open ArithmeticIntersections

variable {s : Scale} {F : LField}

/-- The map from divisors to unit forms also reflects order. -/
theorem TwistLaw.le_iff {R : Arith} {t : Divisor s F → R.Twist} (h : TwistLaw t)
    (m n : Divisor s F) : (t m).form ≤ (t n).form ↔ m ≤ n := by
  refine ⟨fun hmn => ?_, fun hmn => h.mono hmn⟩
  have he : (t n).form = (t (m ⊔ n)).form := by
    refine le_antisymm (h.mono le_sup_right) ((h.sup m n).2 ?_)
    rintro _ (rfl|rfl)
    · exact hmn
    · exact le_rfl
  have hd := congrArg Arith.Form.deg he
  change (t n).deg = (t (m ⊔ n)).deg at hd
  rw [h.deg,h.deg] at hd
  exact sup_eq_right.mp (Divisor.eq_of_deg_le le_sup_right hd.ge).symm

namespace Realization

variable {B : Base} (r : Realization s B) (v : Place F) (a b : ℝ)
  (X Y : Wire s) [PathAPI] [WinAPI] [AdeleBoxBound]

local notation "w" => B.place F v

/-- If given window actions in addition, they are determined on matrices
of limiting normalized log-size ≤0. The hypotheses are:
* additive;
* on admissible global matrices agree with reduction (print; a target
  enlargement that's iso on the window is allowed);
* correct image length (here compared to ours).
-/
theorem recognize_win (g : X.space.grade = Y.space.grade)
    (f : Mat X.space Y.space v.Comp →
      Mor ((w).reduce a b (r.obj X).obj) ((w).reduce a b (r.obj Y).obj))
    (add : ∀ M N, Mat.AtMost M 0 → Mat.AtMost N 0 → f (M+N) = f M + f N)
    (agr : ∀ N, Mat.Admissible N → (N.atPlace v).AtMost 0 →
      f (N.atPlace v) = (w).printMap a b (r.obj X) (r.obj Y) (r.map X Y N))
    (len : ∀ M, Mat.AtMost M 0 →
      (w).len (f M).range.obj = (w).len (r.win v a b X Y M).range.obj)
    {M} (hm : Mat.AtMost M 0) :
    f M = r.win v a b X Y M := by
  obtain ⟨N,hN,e⟩ := Mat.fine_approx g hm (-Arith.width a b)
  have he := e.mono (b := 0) (by simp [Arith.width])
  have hv : (N.atPlace v).AtMost 0 := by
    simpa only [neg_sub, sub_add_cancel] using he.neg.add hm
  have hl := div_left_inj' (w).weight_pos.ne' |>.mp (len _ he)
  rw [(r.win_law v a b).zero X Y g e, Mor.range_zero, B.R.deg_bot] at hl
  have z : f (M - N.atPlace v) = 0 := by
    simpa using (Mor.range_le_ker_iff (g := aid _)).mp
      ((B.R.eq_bot_of_deg_eq_zero hl).le.trans bot_le)
  have p := add _ _ he hv
  rw [sub_add_cancel, z, zero_add, agr N hN hv] at p
  rw [p, (r.stamp X Y hm hN e).eq_print]

end Realization
end OAI.NumberTheory.Langlands.OC
