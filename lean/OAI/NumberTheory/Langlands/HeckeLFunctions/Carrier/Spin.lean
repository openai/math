module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Turn
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Plane
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift.ShiftMore

/-! Turning a wire carrier. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Tower Forms Shadow TimeGroup _root_.CategoryTheory
open scoped Ac ENNReal

variable {n : ℕ} {B : Base} [B.R.NeutralTensor] {T : Tower B} {M : Mosaic T n}

abbrev twist (M : Mosaic T n) (b) := M.toWireLens.tr (T.action (Fin n)) b

theorem twgraph (b : Fin n → T.Z) {X Y} (f : M.S.A X Y) :
    T.act b (M.graph f) = M.graph ((twist M b).arr f) := M.toWireLens.act_graph ..

private theorem back {b b' : Fin n → T.Z} (h : b * b' = 1)
    {X Y} (f : M.S.A X Y) :
    (twist M b').arr ((twist M b).arr f) = f := by
  rw [← M.graph_inj, ← twgraph, ← twgraph]
  exact ((T.action _).act_mul_app ..).symm.trans (by rw [h, WireSys.RightAct.act_one]; rfl)

namespace Plane

variable {k H : Type} [Field k] [Points k] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (P : Plane M.S k n H) (b : Fin n → T.Z)

def spin (X) : P.W.End X ≃ₐ[k] P.W.End X where
  toFun := (twist M b).arr
  invFun := (twist M b⁻¹).arr
  left_inv _ := back (mul_inv_cancel b) _
  right_inv _ := back (inv_mul_cancel b) _
  map_add' := (twist M b).arr_add
  map_mul' _ _ := (twist M b).arr_seq _ _
  commutes' _ := (twist M b).arr_map _

theorem graph {X : P.W.C.Obj} (x : P.W.End X) :
    T.act b (M.graph (KEnd.hom x)) = M.graph (KEnd.hom (P.spin b X x)) :=
  twgraph ..

variable [T.ProductLaws]

set_option backward.isDefEq.respectTransparency.types false in
private theorem cost (e : P.r = M.colors) (i) {X} (x : P.W.End X) :
    P.r.cost i (KEnd.hom (P.spin b X x)) =
      ENNReal.ofReal (scale (b i)) * P.r.cost i (KEnd.hom x) := by
  rw [e, M.cost, M.cost, ← graph, ProductLaws.d_act, ← mul_neg, EReal.toENNReal_mul,
    EReal.real_coe_toENNReal]
  exact_mod_cast (scale_pos _).le

theorem turn (e : P.r = M.colors) (i) :
    Turn (P.W' i) (scale (b i)) (P.spin b) where
  pos := scale_pos _
  rat {X x} hx := by
    change P.r.cost i (KEnd.hom (P.spin b X x)) ≠ ⊤
    rw [cost _ _ e]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx
  height {X x} _ := by
    change (P.r.cost i (KEnd.hom (P.spin b X x))).toReal / _ =
      _ * ((P.r.cost i (KEnd.hom x)).toReal / _)
    rw [cost _ _ e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (scale_pos _).le,
      mul_div_assoc]
  left X Y x := by
    simpa only [Scope.Shift.arr_aid] using! (twist M b).tensor (KEnd.hom x) (aid _)
  right X Y y := by
    simpa only [Scope.Shift.arr_aid] using! (twist M b).tensor (aid _) (KEnd.hom y)

@[expose] def roll (e : P.r = M.colors) {X} (a : Cell P.W X) : Cell P.W X where
  pos := a.pos
  R := a.R
  act := (P.spin b X).toAlgHom.comp a.act
  full := {
    inj := (P.spin b X).injective.comp a.full.inj
    unit x h := by
      apply a.full.unit x
      rw [← (P.spin b X).symm_apply_apply (a.act x)]
      exact h.map _
  }
  rat x := (P.rat_iff _).mpr (fun i => (P.turn b e i).rat (P.rat a i x))

end Plane
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
