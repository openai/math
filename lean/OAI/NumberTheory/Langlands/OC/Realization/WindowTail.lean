module

public import OAI.NumberTheory.Langlands.OC.WindowBasic
public import OAI.NumberTheory.Langlands.OC.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PrintTail
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.OC.LocalProof
import OAI.NumberTheory.Langlands.OC.Realization.Rendered
import OAI.NumberTheory.Langlands.OC.BudgetApprox
import OAI.NumberTheory.Langlands.BF.BFComplete

/-!
Compatibility of ordinary matrix windows with bounded action.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {s : Scale} {B : Base} (r : Realization s B)
variable [PathAPI] [AdeleBoxBound] [WinAPI]

namespace Realization

variable {F : LField} {v : Place F} (X Y : Wire s) {M : Mat X.space Y.space v.Comp}

private theorem appro (g : X.space.grade = Y.space.grade) (h : M.AtMost 0) (w) :
    ∃ N : Mat X.space Y.space F, N.Admissible ∧
      (M - N.atPlace v).AtMost (-w) ∧
      (B.place F v).Printable (r.obj X) (r.obj Y) (r.map X Y N) ∧
      ∀ a b, Arith.width a b = w → r.win v a b X Y M =
        (B.place F v).printMap a b (r.obj X) (r.obj Y) (r.map X Y N) := by
  obtain ⟨N,m,k,e,d⟩ := Mat.approx_one g v h (-w)
  have n : (N.atPlace v).AtMost 0 := e ▸ k.atMost v
  have u : (M - N.atPlace v).AtMost (-w) := by simpa using d.neg
  refine ⟨N, k.admissible, u, r.printable X Y k.admissible n, ?_⟩
  rintro a b rfl
  rw [(r.win_law v a b).congr X Y g h u, r.win_atPlace X Y k.admissible n]

local notation "p" => B.place F v

theorem win_translate (g : X.space.grade = Y.space.grade) (h : M.AtMost 0)
    {a b c d t} (w : Arith.width a b = Arith.width c d) (e : b + t = d) :
    ((p).shift t).map (r.win v a b X Y M) ≫ₐ ((p).translateIso w e (r.obj Y).obj).hom =
      ((p).translateIso w e (r.obj X).obj).hom ≫ₐ r.win v c d X Y M := by
  obtain ⟨_,_,_,k,u⟩ := r.appro X Y g h (Arith.width c d)
  rw [u a b w, u c d rfl]
  exact k.translate w e

/-- At nonpositive price, the bounded action has integral representative,
inducing the window actions on tails. All windows follow by `win_translate`. -/
theorem win_tail [LocalAPI] [(B.place F v).Central]
    (g : X.space.grade = Y.space.grade) (h : M.AtMost 0) :
    ∃ u : Mor ((p).formalF (r.obj X).inB) ((p).formalF (r.obj Y).inB),
      (bd _).map u = (p).bounded.map (r.loc v X Y M) ∧
      ∀ w, Arith.Place.tailAction w u = r.win v (-w) 0 X Y M := by
  have t : M.Tame := ⟨g, _, h⟩
  obtain ⟨u,hu⟩ := BF.bound_integral (r.loc_bound v X Y t h)
  refine ⟨u, hu, fun w ↦ ?_⟩
  obtain ⟨N,k,d,b,e⟩ := r.appro X Y g h (Arith.width (-w) 0)
  rw [e _ _ rfl]
  exact b.tail (r.visible v k) u hu
    (r.loc_spec v X Y t N k _ (d.mono (by simp [Arith.width])))

end Realization

end OAI.NumberTheory.Langlands.OC
