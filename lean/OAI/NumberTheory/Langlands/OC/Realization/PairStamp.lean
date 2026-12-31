module

public import OAI.NumberTheory.Langlands.OC.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PrintCyl
import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
Local ordinary matrices with tensor factors
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Realization

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} {v : Place F} (X Y : Wire s)
  {M : Mat X.space Y.space v.Comp} {a b : ℝ}
variable [PathAPI] [WinAPI] [AdeleBoxBound] (Z : Wire s)

local notation "p" => B.place F v

theorem win_pair (g : X.space.grade = Y.space.grade) (hm : M.AtMost 0) :
    r.win v a b (X.pair Z) (Y.pair Z) (M.tensor (.id _)) =
      (p).lftMap (r.obj X) (r.obj Z) (r.obj Y) (r.win v a b X Y M) ∧
    r.win v a b (Z.pair X) (Z.pair Y) (Mat.tensor (.id _) M) =
      (p).rgtMap (r.obj Z) (r.obj X) (r.obj Y) (r.win v a b X Y M) := by
  obtain ⟨N,hN,e⟩ := Mat.fine_approx g hm (-Arith.width a b)
  have iz := (Mat.budget_id F Z.space).admissible
  have ib : (Mat.id (R := v.Comp) Z.space).AtMost 0 := Mat.atMost_ofFn _
  have s := r.stamp X Y hm hN e
  rw [s.eq_print]
  constructor
  · have u : (M.tensor (.id Z.space) - (N.tensor (.id _)).atPlace v).AtMost (-Arith.width a b) := by
      have k := e.tensor ib
      rw [Mat.atPlace, Mat.map_tensor, Mat.map_id]
      rw [add_zero] at k
      refine Eq.mp (congrArg (fun T => Mat.AtMost T _) ?_) k
      rw [eq_sub_iff_add_eq, ← Mat.add_tensor, sub_add_cancel]
    have t := r.stamp (X.pair Z) (Y.pair Z) ((hm.tensor ib).mono (zero_add _).le) (hN.tensor iz) u
    rw [t.eq_print, (r.good F).tensor hN iz, (r.good F).id]
    exact Arith.Place.print_lft _ _ _ (r.obj Z) _ s.clear
  · have u : (Mat.tensor (.id Z.space) M - (Mat.tensor (.id _) N).atPlace v).AtMost
        (-Arith.width a b) := by
      have k := ib.tensor e
      rw [Mat.atPlace, Mat.map_tensor, Mat.map_id]
      rw [zero_add] at k
      refine Eq.mp (congrArg (fun T => Mat.AtMost T _) ?_) k
      rw [eq_sub_iff_add_eq, ← Mat.tensor_add, sub_add_cancel]
    have t := r.stamp (Z.pair X) (Z.pair Y) ((ib.tensor hm).mono (zero_add _).le) (iz.tensor hN) u
    rw [t.eq_print, (r.good F).tensor iz hN, (r.good F).id]
    exact Arith.Place.print_rgt _ _ (r.obj Z) _ _ s.clear

end Realization
end OAI.NumberTheory.Langlands.OC
