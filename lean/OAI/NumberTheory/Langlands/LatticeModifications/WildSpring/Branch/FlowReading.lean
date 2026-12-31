module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.DuctFactor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Measurement

/-!
# Transporting fee readings through an unfurled tag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

variable {T U V : Trait S} {d : Trickle b O}
  {X : Model O T} {Y : Model O U} {Z : Model O V}
  {D : VDivR X.param} {E : VDivR Y.param} {F : VDivR Z.param}

variable {K : FieldOver R.toGround} {s t : unitBall K.K}
  {J : Setting R} (r : Reading J O) (Q : Pilot S K) (z : J.Stone)

set_option backward.isDefEq.respectTransparency.types false in
lemma eval_same (x : X.space K.ring) (hx : X.param.val x ≠ 0) {c : ℝ} (hc : 0 < c) :
    c • VDivR.eval (K.valEnv hc) x hx =
      VDivR.eval (K.valEnv zero_lt_one) x hx := by
  apply RealCoeff.ext
  intro a
  rw [LinearMap.smul_apply, VDivR.eval_of, VDivR.eval_of, smul_eq_mul]
  induction a with
  | div L =>
    have eq (m : ℝ) : c * (m / c) = m / 1 := by
      rw [mul_div_cancel₀ _ hc.ne', div_one]
    exact eq _

lemma measure_same (hs : 0 < -Real.log ‖s‖) (h : ∃! x, X.Arrived r s Q z x)
    {x} (hx : X.Arrived r s Q z x) :
    X.measure r s Q z = VDivR.eval (K.valEnv zero_lt_one) x (hx.touch hs).hx := by
  rw [Model.measure_spec hs h hx]
  exact eval_same x _ hs

variable {r Q z}

lemma Trickle.arrived (d : Trickle b O) (st : b.Streams s t) {y}
    (hy : r.Arrived t Q z y) (hc : b.Clear (O.t.app y)) :
    r.Arrived s Q z (d.tip y hc) where
  param := by
    change drop (O.t.app _) = _
    rw [d.t_tip, b.drop_run, show drop (O.t.app y) = _ from hy.param]
    exact st
  data := (d.base_tip ..).trans hy.data
  pick := by
    rw [d.map_tip,d.sp_tip]
    · exact hy.pick
    · rw [hy.pick]
      exact (r.pick _ _).2

lemma Flows.measure (g : Flows d D E) (st : b.Streams s t)
    (hs : 0 < -Real.log ‖s‖) (ht : 0 < -Real.log ‖t‖)
    (xo : ∃! x, X.Arrived r s Q z x) (yo : ∃! y, Y.Arrived r t Q z y) :
    X.measure r s Q z D = Y.measure r t Q z E := by
  obtain ⟨y,hy⟩ := yo.exists
  let a := hy.touch ht
  have n : ¬ IsUnit (Y.param.val y) := fun u =>
    one_ne_zero (a.norm.symm.trans (a.A.val_isUnit u))
  have hc : b.Clear (Y.flexBase.app y) := b.clear_local n
  obtain ⟨x,h0,e,eq⟩ := g.turn (K.valEnv zero_lt_one) y hc a.hx
  have hx : X.Arrived r s Q z x := by
    erw [Model.Arrived, e]
    exact d.arrived st hy hc
  rw [measure_same _ _ _ hs xo hx,measure_same _ _ _ ht yo hy]
  exact eq

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
