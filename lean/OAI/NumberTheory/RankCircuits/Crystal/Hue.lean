module
-- OAI.NumberTheory.EllipticRank changes: pointed observation in Pod.
public import OAI.NumberTheory.RankCircuits.Crystal.Lift
public import OAI.NumberTheory.RankCircuits.Marker.Packet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)

open Igneous.Rack (paintPacket paintCell tug)
open Matrix

variable (a : StdDuet r) (s : r.Paint) (ρ : r.Registry u)

def tugCord : Cord r u →+ Cord r u :=
  Igneous.stir s.mat.valᵀ

lemma tug_onCord (f : Duo u →+ Duo u) (v : Cord r u) :
    tugCord s (onCord f v) = onCord f (tugCord s v) := by
  funext j
  change (∑ k, _ • f (v k)) = f (∑ k, _ • v k)
  rw [map_sum]
  simp only [map_zsmul]

lemma tug_block :
    block a (tug s ρ) = tugCord s (block a ρ) := by
  funext j i
  rw [tugCord, Igneous.stir_apply, Finset.sum_apply]; rfl

lemma tug_thread (v : Cord r u) :
    tug s (thread a v) = thread a (tugCord s v) := by
  refine block_ext a (by rw [tug_block, block_thread, block_thread]) ?_
  intro k hk j
  rw [Rack.tug_apply]
  simp only [thread_out _ _ hk, smul_zero, Finset.sum_const_zero]

lemma tug_twirl (f : AddAut (Duo u)) :
    tug s (twirl a f ρ) = twirl a f (tug s ρ) := by
  rw [twirl_def, twirl_def, map_add, tug_thread, map_sub, tug_onCord, tug_block]

lemma painted_relay (g : Perm (r.Registry u)) (f : Perm (r.Packet u))
    (hg : ∀ ρ, tug s⁻¹ (g ρ) = g (tug s⁻¹ ρ))
    (hf : Commute f (paintPacket u s)) :
    Commute (relay g f) (paintCell u s) := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine Rack.cell_ext (hg x.1).symm ?_
  rw [relay_obs, Rack.observe_paintCell, Rack.observe_paintCell, relay_obs, ← Equiv.Perm.mul_apply,
    ← map_mul, hf.eq, map_mul, Equiv.Perm.mul_apply]

lemma painted_warp (w : Perm (Note u a)) :
    Commute (warp a w) (paintPacket u s) := by
  apply Equiv.ext; intro x; rfl

lemma painted_spin (f : AddAut (Duo u)) :
    Commute (spin a f) (paintCell u s) :=
  painted_relay _ _ _ (fun _ => tug_twirl ..) (painted_warp ..)

lemma painted_hush :
    hush (tug s⁻¹ ρ) * paintCell u s = paintCell u s * hush ρ := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine Rack.cell_ext (map_add (tug s⁻¹) ρ x.1).symm ?_
  rw [hush_obs, Rack.observe_paintCell, Rack.observe_paintCell, hush_obs]

lemma painted_shift :
    cellShift (tug s⁻¹ ρ) * paintCell u s = paintCell u s * cellShift ρ := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Rack.paintCell_shift,
    ← Rack.tug_mul, inv_mul_cancel, Rack.tug_one]

variable {a} {b : StdDuet r} (h : a.Next b)

lemma painted_swing :
    Commute (swing h u) (paintCell u s) :=
  painted_relay _ _ _ (fun _ => rfl) (by apply Equiv.ext; intro; rfl)

lemma painted_flex (w : Perm (Note u a)) :
    Commute (flex w) (paintCell u s) :=
  painted_relay _ _ _ (fun _ => rfl) (painted_warp ..)

lemma painted_vault (U : Duo u →+ Duo u) (w : Perm (Note u a)) :
    Commute (vault h U w) (paintCell u s) := by
  refine promote_comm _ _ _ _ _ (tugCord s⁻¹) (fun _ => tug_block ..) ?_ ?_
    ((painted_swing ..).mul_left (painted_flex ..))
  · intro v
    change send _ _ _ _ * _ = _ * send _ _ _ _
    rw [send, send, ← tug_onCord, ← tug_thread, ← tug_thread,
      mul_assoc, painted_hush, ← mul_assoc, painted_shift, mul_assoc]
  · intro v
    change cellShift _ * _ = _ * cellShift _
    rw [← tug_thread, painted_shift]

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
