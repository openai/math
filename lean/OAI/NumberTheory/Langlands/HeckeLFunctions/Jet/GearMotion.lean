module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cart
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk.Warm
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Move
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain

/-!
# Charging a jam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Pairing Forms _root_.CategoryTheory

section

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {k : Type} [Field k]
  {R : Arith} {P : S.Paint R} {n : ℕ}
  {D : S.Desk k} {r : S.Flares n} (h : D.Family r)
  {B : CommAlgCat.{0} k} (w : D.pool.Word)
  (act : B →ₐ[k] D.m.R)

def deskKey (h : D.Family r)
    (op : B → S.A (D.obj w) (D.obj w)) (put : ∀ b, D.put w (op b) = act b) :
    Key D.scalar B S (D.obj w) where
  op := {
    toFun := op
    map_one' := h.all.good.inj w <| by
      change D.put w _ = D.put w _
      rw [put, map_one]
      exact (h.all.good.aid w).symm
    map_mul' x y := h.all.good.inj w <| by
      change D.put w _ = D.put w _
      rw [put, map_mul, ← put, ← put]
      exact (h.all.good.seq w _ _).symm
    map_zero' := h.all.good.inj w <| by
      change D.put w _ = D.put w _
      rw [put, map_zero]
      have ha : D.put w (0 + 0) = _ := h.all.good.add w 0 0
      change D.put w (0 + 0) = D.put w 0 + D.put w 0 at ha
      rw [add_zero] at ha
      exact add_left_cancel ((add_zero _).trans ha)
    map_add' x y := h.all.good.inj w <| by
      change D.put w _ = D.put w _
      rw [put, map_add, ← put, ← put]
      exact (h.all.good.add w _ _).symm }
  scal a := h.all.good.inj w <| by
    change D.put w (op _) = D.put w _
    rw [put, act.commutes]
    exact (h.all.good.scalar w a).symm

include h in
lemma reflects {i} (gray : P.Gray) (cost : P.Match (r.beam i))
    (rat : ∀ b, (D.s r.total).rat (act b))
    (q : Key D.scalar B S (D.obj w)) (put : ∀ b, D.put w (q.op b) = act b) :
    Mirrors q P (D.meter (r.beam i)) act := by
  have hr b := h.rat i (rat b)
  have rf b : (r.beam i).rat (q.op b) :=
    (h.fit i).rat (w := w) |>.mp <| by rw [put]; exact hr _
  refine ⟨?_, ⟨(h.fit i).regular,(h.warm i).carries⟩, hr, ?_⟩
  · intro b
    apply Bundle.pole_lt_top.mp
    change (P.form _).pole (P.form _) (P.arr (q.op b)) < _
    erw [gray.pole, ← cost]
    exact lt_top_iff_ne_top.mpr (rf b)
  · intro b
    rw [← put]
    refine ((h.fit i).height (w := w) (rf b)).trans ?_
    change _ = ((P.form _).pole (P.form _) (P.arr (q.op b))).toReal /
      R.rank (P.bundle _).gen
    erw [gray.pole, ← cost, bundle_mass, div_eq_mul_inv]

end
variable [Division]
  {C : Ac.{0}} [Tensor C] {S T O : Scope C}
  {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  {R : Arith} {P : O.Paint R} {d n : ℕ} {U : Studio T k}
  {V : U.Venue S n} {i j : Fin n} {e : O.Shift T}
  {v : V.Valid} {a : v.hall.Action}
  {s t : Shoot V.k₀ P d}

lemma jam_touch (x : Axle V P e i) (y : Axle V P e j)
    (r : Cart U s) (l : Cart U t)
    (J : (r.seed x a).Jam (l.seed y a)) :
    Touch s t x.x y.x (J.cost (v.colors a) i j) := by
  let Y : C := J.spec.obj
  refine ⟨Y, ?_, ?_⟩
  · rw [x.x.j.e.mass_eq, ← v.hall.d.size]
    exact J.size
  · let q := deskKey (r := V.r) (D := V.D) J.word J.act v.family J.op J.put
    refine ⟨J.S,J.f,J.g,q,V.D.m.R, inferInstance, inferInstance, J.act,
      V.D.meter (V.r.beam i), V.D.meter (V.r.beam j), J.D,
      J.good, J.left, ?_,
      reflects v.family J.word J.act x.gray x.cost J.rat q J.put,
      reflects v.family J.word J.act y.gray y.cost J.rat q J.put, J.lift, rfl⟩
    exact fun b => (J.right b).trans <| congrArg (fun f => S.i s.X ◁ₐ f)
      (y.x.j.whisker (t.q.op b) Y).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
