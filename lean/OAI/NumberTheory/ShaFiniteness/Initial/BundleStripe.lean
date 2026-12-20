module
public import OAI.NumberTheory.ShaFiniteness.Initial.World
public import OAI.NumberTheory.ShaFiniteness.Initial.ProdFits
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Bench
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Pi

/-!
# Realifying the branch-column budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

open SaleRow

namespace Port

variable {u : Port}
  {X Y : u.z.C.Obj} {X' Y' : HPrime → u.z.H.Obj}
  {a : u.z.curve.Bundle X X'} {b : u.z.curve.Bundle Y Y'}

private theorem rack_fits (h : RC.Fits a) (n) : RC.Fits (a.rack n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact h.prod ih

private theorem rack_column (a : u.z.curve.Bundle X X') {n}
    (f : Fin (n+1) → X ⟶ₕ Y) (i : Fin (n+1)) :
    ∃ e, (stripe f).comp e = f i ∧ ∃ e', a.Arrow (a.rack n) e e' := by
  induction n with
  | zero =>
    rw [show i = 0 by omega]
    exact ⟨_, (f 0).comp_id, _, a.arrow_id⟩
  | succ n ih =>
    change ∃ e, ((f 0).copair (stripe (fun j => f j.succ))).comp e = f i ∧
      ∃ e', a.Arrow (a.prod (a.rack n)) e e'
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨_,by ext; simp,_,a.arrow_inl (a.rack n)⟩
    · obtain ⟨e,h,e',k⟩ := ih (fun j => f j.succ) j
      refine ⟨_,?_,_, (a.arrow_inr _).comp k⟩
      rw [← h]
      ext; simp

theorem fee_blocks {ι : Type} [Fintype ι] {n} {A B : u.W.Bundle}
    (l : u.rc.Link a A) (m : u.rc.Link b B)
    (f : Fin (n+1) → X ⟶ₕ Y) {c : ℝ}
    (h : (a.rack n).pole b (stripe f) ≤ₐ[2] u.z.G.ofReal c)
    (col : ι → (A.obj ⟶ₒ B.obj))
    (lift : ∀ i, ∃ j, col i = l.cold.map m.cold (f j)) :
    (WC.Bundle.pi fun _ : ι => A).Fee B (∑ i, (col i).comp (Stage.Obj.eval (fun _ => A.obj) i)) c := by
  obtain ⟨T,⟨k⟩⟩ := u.rc.has _ (rack_fits l.fits n)
  let g := k.cold.map m.cold (stripe f)
  have cols (i : ι) : ∃ d, col i = g.comp d ∧ A.Integral T d := by
    obtain ⟨j,hj⟩ := lift i
    obtain ⟨e,he,_,ha⟩ := rack_column a f j
    refine ⟨_,?_,l.integral k e (by rtrop only [ha.pole])⟩
    rw [hj, ← he]
    exact l.cold.map_comp k.cold m.cold _ _
  choose d hd hI using cols
  have e : (∑ i, (col i).comp (Stage.Obj.eval (fun _ => A.obj) i)) =
      g.comp (∑ i, (d i).comp (Stage.Obj.eval _ i)) := by
    ext
    simp [hd]
  refine Eq.mpr (congrArg (fun f => (WC.Bundle.pi fun _ : ι => A).Fee B f c) e) ?_
  exact (k.fee m _ h).comp_integral
    (WC.Bundle.Integral.sum fun i _ => (hI i).comp (WC.Bundle.integral_eval (fun _ => A) i))

end OAI.NumberTheory.ShaFiniteness.Init.Port
