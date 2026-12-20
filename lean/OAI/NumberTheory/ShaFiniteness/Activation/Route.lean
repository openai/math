module

public import OAI.NumberTheory.ShaFiniteness.Direct.Warp
public import OAI.NumberTheory.ShaFiniteness.FS.BAction

/-!
# Routing by branch gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace Script

variable (D : Script)

def gates : (D.Br → Gate) →* D.Bop where
  toFun g σ := Op.gate (g σ)
  map_one' := funext fun _ => Op.gate_one
  map_mul' _ _ := funext fun _ => Op.gate_mul _ _

theorem gates_apply (g σ) : D.gates g σ = Op.gate (g σ) := rfl

theorem good_gates (g) : (D.gates g).Good := fun _ => Op.good_gate _

theorem rat_gates (g) : (D.gates g).Rat := (D.good_gates g).rat

theorem costs_gates (g) : (D.gates g).Costs 0 := fun _ => (Op.cost_gate ..).le

end Script

namespace BAction

variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

theorem act_gates_mul (g h) :
    P.act (D.gates (g * h)) = P.act (D.gates g) * P.act (D.gates h) := by
  rw [map_mul, P.act_mul (D.rat_gates _) (D.rat_gates _)]

theorem gates_bijective (g) : Function.Bijective (P.act (D.gates g)) :=
  Hom.bijective_action (fun g => P.act (D.gates g)) (by simp) P.act_gates_mul g

theorem vert_gate_bijective (g) : Function.Bijective (P.vert (Op.gate g)) :=
  P.gates_bijective (fun _ => g)


variable [C.Full] [FlagTheory.{1}]

def route (g : D.Br → Gate) : F V.Cut → F V.Cut :=
  warp (P.act (D.gates g))

theorem cut_route (g x t) :
    cut (P.route g x) t = (P.act (D.gates g)).map (cut x t) :=
  cut_warp (P.gates_bijective _) x t

@[simp] theorem route_one (x) : P.route 1 x = x := by simp [route]

theorem route_mul (g h x) : P.route (g*h) x = P.route g (P.route h x) := by
  rw [route, P.act_gates_mul,
    warp_mul (P.gates_bijective _) (P.gates_bijective _)]
  rfl

theorem isometry_route (g) : Isometry (P.route g) :=
  isometry_warp _

@[simp] theorem dist_route (g x y) : dist (P.route g x) (P.route g y) = dist x y :=
  dist_warp ..

@[simp] theorem pair_route (g x y) : pair (P.route g x) (P.route g y) = pair x y :=
  pair_warp ..

theorem route_cadd (g x y) :
    P.route g (cadd x y) = cadd (P.route g x) (P.route g y) :=
  warp_cadd ..

theorem route_clip (g x a b) :
    P.route g (clip x a b) = clip (P.route g x) a b :=
  warp_clip ..

end BAction
end OAI.NumberTheory.ShaFiniteness
