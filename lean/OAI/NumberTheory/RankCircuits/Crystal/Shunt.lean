module
-- OAI.NumberTheory.EllipticRank changes: Pod for ear and spare.
public import OAI.NumberTheory.RankCircuits.Crystal.Chime
public import OAI.NumberTheory.RankCircuits.Lantern.Parallel
public import OAI.NumberTheory.RankCircuits.Crystal.Swap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance hearPod observe packCell cellShift)

open Igneous.Rack (actorShift)
variable (b : StdDuet r)

def shunt : Perm (r.Cell u) where
  toFun x := packCell x.1 (hearPod (advance (thread b (block b x.1))) (observe x))
  invFun x := packCell x.1 ((hearPod (advance (thread b (block b x.1))))⁻¹ (observe x))
  left_inv x := by simp
  right_inv x := by simp

lemma shunt_obs (x : r.Cell u) : observe (shunt b x) =
    hearPod (advance (thread b (block b x.1))) (observe x) := by simp [shunt]

lemma shunt_fst (x : r.Cell u) : (shunt b x).1 = x.1 := rfl

lemma shunt_hush (v : Cord r u) :
    shunt b * hush (thread b v) = cellShift (thread b v) * shunt b := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  refine Rack.cell_ext (by rw [shunt_fst,hush_fst,shift_fst,shunt_fst]) ?_
  rw [shunt_obs,Rack.observe_cellShift,shunt_obs,hush_obs,hush_fst,map_add,map_add,
    block_thread,Rack.advance_add,map_mul,Equiv.Perm.mul_apply]

lemma shunt_flat {ρ : r.Registry u} (h : block b ρ = 0) :
    Commute (shunt b) (cellShift ρ) := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  refine Rack.cell_ext (by rw [shunt_fst,shift_fst,shift_fst,shunt_fst]) ?_
  rw [shunt_obs,Rack.observe_cellShift,Rack.observe_cellShift,shunt_obs,
    shift_fst,map_add,h,zero_add,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,
    ← map_mul,← map_mul,← Rack.advance_add,
    ← Rack.advance_add,add_comm]

lemma shunt_parallel {k} (h : Outside b k) :
    Rack.Parallel k (masthead (shunt (u:=u) b)) := by
  intro x hx
  apply masthead_shift
  intro d; apply shunt_flat
  funext j i
  exact hx d (b.slot i,j) (h i)

lemma shunt_inv_obs (ρ : r.Registry u) (h : ∀ k, Outside b k → ∀ j, ρ (k,j) = 0) (x) :
    observe ((shunt b)⁻¹ (cellShift ρ x)) = observe ((shunt b)⁻¹ x) := by
  have e : thread b (block b ρ) = ρ :=
    block_ext b (block_thread ..) (fun k hk j => by rw [thread_out _ _ hk, h k hk])
  have sh := shunt_hush b (block b ρ)
  rw [e] at sh
  rw [← Equiv.Perm.mul_apply, show (shunt b)⁻¹ * cellShift ρ = hush ρ * (shunt b)⁻¹ by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, sh, mul_inv_cancel_right],
    Equiv.Perm.mul_apply,hush_obs]

lemma shunt_block {a b : StdDuet r} (h : a.Next b)
    (v w : Cord r u) :
    (shunt b)⁻¹ * cellShift (thread a v + thread b w) =
      (cellShift (thread a v) * hush (thread b w)) * (shunt b)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc,
    (shunt_flat b (block_ab h v)).eq, mul_assoc _ (shunt b), shunt_hush,
    ← mul_assoc _ _ (shunt b), mul_inv_cancel_right, shift_add]

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
