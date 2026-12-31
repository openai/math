module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Poster
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Balancing batteries

The flare scales in unit `1/Y-marker`. So does the auxiliary
battery in the packing it lifts into. Use both, the former on the
Y (playbill) side, the latter on the X (notice) side. To balance
back up to macroscopic scale, add a common spectator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

namespace Ticket

variable (t : Ticket o)

theorem box (_o : Opera x y v U w) (i : I) :
    ∃ X, (B.bench i).rank X = y.wharf.st.unit w.right.mark i :=
  (B.bench i).has_rank _ (y.wharf.st.unit_pos _ _).le

def fan (_t : Ticket o) (i : I) := (box o i).choose

def balcony (i : I) :=
  t.battery i ⊗ₒ t.fan i

def left (i : v.Years) :=
  t.flare.D i ⊗ₒ t.balcony i.2

def right (i : v.Years) :=
  t.flare.E i ⊗ₒ t.fan i.2

lemma balcony_rank :
    Tendsto (fun i => (B.bench i).rank (t.balcony i)) v.wheel.U.f (𝓝 1) := by
  rw [o.right.uf]
  have e := o.ready.satellite.tends
  change Tendsto _ _ (𝓝 (PIT.rank _ _ w.satellite.box)) at e
  rw [o.clear.unit] at e
  have g := (o.ready.right.1.factor.mul e)
  rw [mul_one] at g
  apply g.congr
  intro i
  simp only [Grain.sheet,Grain.box,weight_word,balcony,battery,Bench.rank_tensor,Bench.rank_unit,
    fan,(box o i).choose_spec]
  ring

lemma left_rank :
    Tendsto (fun i => (B.bench i.2).rank (t.left i)) v.st.U.f (𝓝 1) := by
  refine (t.balcony_rank.comp (v.turret.snd _)).congr'
    (t.scale.mono fun i h => ?_)
  dsimp only [Function.comp_apply]
  rw [left,Bench.rank_tensor,h.1,one_mul]

lemma right_rank :
    Tendsto (fun i => (B.bench i.2).rank (t.right i)) v.st.U.f (𝓝 t.mass⁻¹) := by
  refine tendsto_const_nhds.congr' (t.scale.mono fun i h => ?_)
  dsimp only
  rw [right,Bench.rank_tensor,h.2,fan,(box o i.2).choose_spec,
    mul_inv, mul_assoc, inv_mul_cancel₀ (y.wharf.st.unit_pos _ _).ne', mul_one]

end Ticket

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
