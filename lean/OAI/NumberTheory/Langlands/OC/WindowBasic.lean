module

public import OAI.NumberTheory.Langlands.OC.Window
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintZero
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorSingle
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize

/-!
# Window action: on global matrices
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open ArithmeticIntersections
open scoped Ac

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} {v : Place F} {a b : ℝ}

open Filter in
lemma Mat.Admissible.budget_at {X Y : Space s} {M : Mat X Y F} {c : ℝ}
    (h : M.Admissible) (hc : (M.atPlace v).AtMost c) :
    ∃ m : Divisor s F, M.Budget m ∧ m.coeff v ≤ c := by
  by_cases hz : ∀ᶠ i in s.U, M i = 0
  · exact ⟨.single s v c,
      (Mat.budget_zero h.grade _).congr (hz.mono fun _ hi => hi.symm), (Divisor.coeff_single ..).le⟩
  · exact ⟨_,h.budget,(h.atMost_iff (Ultrafilter.eventually_not.mpr hz) v c).mp hc⟩

namespace Realization
variable (X Y : Wire s)

lemma WinSpec.eq_print {M f} (hf : r.WinSpec v a b X Y M f)
    {N : Mat X.space Y.space F} (hN : N.Admissible)
    (p : (B.place F v).Printable (r.obj X) (r.obj Y) (r.map X Y N))
    (e : (M - N.atPlace v).AtMost (-Arith.width a b)) :
    f = (B.place F v).printMap a b (r.obj X) (r.obj Y) (r.map X Y N) := by
  rcases p.present with ⟨C,i,j,_,iE,eqn⟩
  rw [← (iE a b).monic.cancel, hf N hN e C i j eqn, p.print_square _ _ _ eqn]

variable [PathAPI] {N : Mat X.space Y.space F}

lemma printable (hN : N.Admissible) (hv : (N.atPlace v).AtMost 0) :
    (B.place F v).Printable (r.obj X) (r.obj Y) (r.map X Y N) := by
  rcases hN.budget_at hv with ⟨m,h,c⟩
  exact ((r.good F).budget h).printable_of_le (r.split m _) c

lemma print_zero (hN : N.Admissible) (hv : (N.atPlace v).AtMost (-Arith.width a b)) :
    (B.place F v).printMap a b (r.obj X) (r.obj Y) (r.map X Y N) = 0 := by
  rcases hN.budget_at hv with ⟨m,h,c⟩
  exact ((r.good F).budget h).print_eq_zero (r.split m _) c

lemma win_atPlace [WinAPI] (hN : N.Admissible) (hv : (N.atPlace v).AtMost 0) :
    r.win v a b X Y (N.atPlace v) =
    (B.place F v).printMap a b (r.obj X) (r.obj Y) (r.map X Y N) :=
  WinSpec.eq_print r X Y ((r.win_law v a b).spec _ _ hN.grade hv)
    hN (r.printable _ _ hN hv) (by rw [sub_self]; exact Mat.atMost_zero _)

end Realization
end OAI.NumberTheory.Langlands.OC
