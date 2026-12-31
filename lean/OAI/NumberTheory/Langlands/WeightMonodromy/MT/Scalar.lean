module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
public import OAI.NumberTheory.Langlands.EN.Metric

import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Splice
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Orthogonal
import OAI.NumberTheory.Langlands.EN.GeoBasic
import Mathlib.Tactic.Abel

/-!
# Pull criterion by shear displacement

A Pythagorean variant of the gap computation used in W3.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

variable {G : Geo finiteKit} {A C : AL}

private def shearWire (A C : AL) (f : A →+ C) :
    A.prod C ≃+ A.prod C where
  toEquiv := (shear C (⟨f,True.intro⟩ : Lab.Map A.lab C.lab)).toEquiv
  map_add' x y := by
    refine Prod.ext rfl ?_
    change x.2 + y.2 + f (x.1 + y.1) = x.2 + f x.1 + (y.2 + f y.1)
    rw [map_add]
    abel

public lemma pulls_of_distance [EmMetricTheorem] [Control G] [Split G]
    {x : Em G A} {y : Em G C} (f : A →+ C)
    (hx : Em.c G A 0 ≤ x) (h : Sees y x.state f)
    (d :
      let e := shear C (⟨f,True.intro⟩ : Lab.Map A.lab C.lab)
      let p := (0 : State G A.lab) ⊗ₑ y.state
      dist p (push e.symm p) ^ 2 = 2 * dist x.state 0 ^ 2) :
    Pulls x y f := by
  rw [Em.c_zero] at hx
  let a := shearWire A C f
  let e := wireGate (A.prod C) _ a.symm
  let p := (0 : Em G A).pair y
  let q := rewire _ a.symm p
  let z := x.pair y
  have ep : q.state = push e p.state := rfl
  have ez : push e z.state = z.state := by
    have hh : push e.symm z.state = z.state := h
    exact (congrArg (push e) hh.symm).trans (push_push_symm _ _)
  have hp : p ≤ z := Em.pair_mono hx le_rfl
  have hq : q ≤ z := by
    rw [Em.le_def, ep, ← ez]
    exact (Em.le_def.mp hp).transport _ (.id _) e e (fun _ _ => map_add a.symm _ _)
  have join : z = p ⊔ q := by
    change dist p q ^ 2 = 2 * dist x.state 0 ^ 2 at d
    apply eq_sup_of_right_angle hp hq
    have d' : dist q z = dist p z := by
      rw [← Em.dist_state,ep, ← ez,dist_push, Em.dist_state]
    rw [d', ← two_mul,d]
    rw [show dist p z = dist (0 : State G A.lab) x.state from dist_tens_tens_right .., dist_comm]
  intro X b v
  rw [Em.c_zero]
  refine ⟨fun k => ⟨k.mono hx,k.comp f h⟩, ?_⟩
  rintro ⟨hu,hv⟩
  have hp : Sees p b (fun t => (v t,0)) :=
    sees_pair_iff.mpr ⟨hu,Sees.const ..⟩
  have hq : Sees q b (fun t => (v t,0)) := by
    refine (sees_rewire _ _ _ _ _).mpr (sees_pair_iff.mpr ⟨hu,?_⟩)
    change Sees y b (fun t => 0 + f (v t))
    simpa only [zero_add]
  have j := sees_sup_iff.mpr ⟨hp,hq⟩
  rw [← join] at j
  exact (sees_pair_iff.mp j).1

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

