module
-- OAI.NumberTheory.EllipticRank changes: pointed observation in Pod.
public import OAI.NumberTheory.RankCircuits.Crystal.Swap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)

section
variable {V X : Type*} [AddCommGroup V]

/-- Action transmitting the clock ("tick"). -/
structure Tether (t : X → V) where
  act : V → Perm X
  add : ∀ u v, act (u+v) = act u * act v
  tick : ∀ v x, t (act v x) = v + t x

variable {t : X → V} (A B : Tether t) (P : Perm X)

lemma Tether.add_apply (u v : V) (x) :
    A.act (u+v) x = A.act u (A.act v x) := by
  rw [A.add]; rfl

lemma Tether.zero (x) : A.act 0 x = x :=
  (A.act 0).injective (by rw [← A.add_apply, add_zero])

/-- Promote a map on the central tick equivariantly. -/
def carry (x : X) := B.act (t x) (P (A.act (-t x) x))

lemma carry_tick (h : ∀ x, t (P x) = t x) (x) :
    t (carry A B P x) = t x := by
  rw [carry, B.tick, h, A.tick, neg_add_cancel, add_zero]

lemma carry_cancel (h : ∀ x, t (P x) = t x) (x) :
    carry B A P⁻¹ (carry A B P x) = x := by
  rw [carry, carry_tick _ _ _ h, carry, ← B.add_apply, neg_add_cancel, B.zero]
  simp [← A.add_apply, A.zero]

variable (h : ∀ x, t (P x) = t x)

def promote (h : ∀ x, t (P x) = t x) : Perm X where
  toFun := carry A B P
  invFun := carry B A P⁻¹
  left_inv := carry_cancel _ _ _ h
  right_inv x := carry_cancel B A P⁻¹
    (fun y => (h (P⁻¹ y)).symm.trans (congrArg t (P.right_inv _))) x

lemma promote_act (v) :
    promote A B P h * A.act v = B.act v * promote A B P h := by
  apply Equiv.ext; intro x
  change carry A B P (A.act v x) = B.act v (carry A B P x)
  rw [carry, A.tick, B.add_apply, ← A.add_apply, neg_add_rev, neg_add_cancel_right]
  rfl

lemma promote_comm (Q : Perm X) (f : V →+ V)
    (ht : ∀ x, t (Q x) = f (t x))
    (ha : ∀ v, A.act (f v) * Q = Q * A.act v)
    (hb : ∀ v, B.act (f v) * Q = Q * B.act v)
    (hp : Commute P Q) :
    Commute (promote A B P h) Q := by
  apply Equiv.ext; intro x
  change carry A B P (Q x) = Q (carry A B P x)
  rw [carry, ht, ← map_neg, ← Equiv.Perm.mul_apply _ Q, ha, Equiv.Perm.mul_apply Q,
    ← Equiv.Perm.mul_apply _ Q, hp.eq, Equiv.Perm.mul_apply Q, ← Equiv.Perm.mul_apply _ Q,
    hb]
  rfl

end

def tick (b : StdDuet r) (x : r.Cell u) := block b x.1

def flex {a : StdDuet r} (w : Perm (Note u a)) : Perm (r.Cell u) :=
  relay 1 (warp a w)

lemma flex_obs {a : StdDuet r} (w : Perm (Note u a)) (x) :
    observe (flex w x) = Rack.hearPod (warp a w) (observe x) :=
  relay_obs ..

def send (a b : StdDuet r) (U : Duo u →+ Duo u) (v : Cord r u) : Perm (r.Cell u) :=
  cellShift (thread a (onCord U v)) * hush (thread b v)

variable {a b : StdDuet r} (h : a.Next b)
variable (U : Duo u →+ Duo u) (w : Perm (Note u a))

def sends (h : a.Next b) (U : Duo u →+ Duo u) : Tether (tick (u:=u) b) where
  act := send a b U
  add _ _ := by
    unfold send
    rw [map_add, map_add, map_add, shift_add, hush_add]
    exact (hush_comm ..).symm.mul_mul_mul_comm ..
  tick _ _ := by
    rw [send, Equiv.Perm.mul_apply, tick, shift_fst, hush_fst, map_add, map_add,
      block_ab h, block_thread, zero_add]; rfl

def receives (b : StdDuet r) : Tether (tick (u:=u) b) where
  act v := cellShift (thread b v)
  add _ _ := by rw [map_add, shift_add]
  tick v x := by rw [tick, shift_fst, map_add, block_thread]; rfl

/-- Step map. -/
def vault : Perm (r.Cell u) :=
  promote (sends h U) (receives b) (swing h u * flex w) (fun _ => rfl)

lemma vault_apply (x) :
    vault h U w x =
      cellShift (thread b (tick b x))
        (swing h u (flex w (send a b U (-tick b x) x))) := rfl

lemma vault_send (v) :
    vault h U w * send a b U v = cellShift (thread b v) * vault h U w :=
  promote_act (sends h U) (receives b) _ (fun _ => rfl) _

lemma vault_flat (ρ : r.Registry u) (ha : block a ρ = 0) (hb : block b ρ = 0) :
    Commute (vault h U w) (cellShift ρ) := by
  refine promote_comm _ _ _ _ _ (AddMonoidHom.id _) ?_ ?_ ?_ ?_
  · intro x; rw [tick, shift_fst, map_add, hb, zero_add]; rfl
  · intro v; exact ((shift_comm ..).mul_left (hush_comm ..)).eq
  · intro v; exact (shift_comm ..).eq
  · exact (swing_flat h _ ha hb).mul_left (warp_passive _ _ _ ha)

/-- All packet components except reservoir tail. -/
structure Also (x y : r.Packet u) : Prop where
  lid : Wire.lid x = Wire.lid y
  lines : Wire.lines x = Wire.lines y
  tag : header (drum x) = header (drum y)

variable {U w h}

lemma sw_warp_send (good : Unravels h U w) (v : Cord r u) (x) :
    Also
      (advance (thread b v) (sw h (warp a w x)))
      (sw h (warp a w (advance (thread a (onCord U v)) x))) := by
  have bu (z) : note b (warp a w z) = note b z := funext fun i => warp_out _ _ _ (b_out h i)
  refine ⟨rfl, both_lines (a:=a) (b:=b) ?_ ?_ ?_, ?_⟩
  · rw [flat_note _ (block_ba h _), note_a_sw, note_a_sw, warp_drum, warp_drum, drum_advance,
      bu, bu, flat_note _ (block_ab h _)]
  · rw [note_advance, block_thread, note_b_sw, note_b_sw, warp_note, warp_note, note_advance,
      block_thread, play_onCord, good.port, lid_sw, warp_lid]
  · intro k ha hb
    rw [thread_static _ _ hb, sw_out _ _ _ ha hb, sw_out _ _ _ ha hb, warp_out _ _ _ ha,
      warp_out _ _ _ ha, thread_static _ _ ha]
  · rw [drum_advance, drum_sw, drum_sw, warp_note, warp_note, note_advance,
      block_thread, play_onCord]
    exact (good.tag ..).symm

variable (h U w)

/-- Recoding witness at the current clock. Observation is now via `hearPod`. -/
def code (v : Cord r u) : Perm (r.Packet u) :=
  advance (thread b v) * swingPacket h u * warp a w *
    (advance (thread a (onCord U v)))⁻¹

private lemma act_four {X Y : Type*} (f : Perm X →* Perm Y)
    (a b c d : Perm X) (x y : Y) (h : f d x = y) :
    f a (f b (f c x)) = f (a*b*c*d⁻¹) y := by rw [← h]; simp

lemma vault_obs (x) :
    observe (vault h U w x) = Rack.hearPod (code h U w (tick b x)) (observe x) := by
  rw [vault_apply, Rack.observe_cellShift, swing_obs, flex_obs]
  have e : send a b U (tick b x) (send a b U (-tick b x) x) = x := by
    change (sends h U).act _ ((sends h U).act _ x) = _
    rw [← Tether.add_apply, add_neg_cancel, Tether.zero]
  unfold code
  apply act_four
  have o := congrArg Rack.observe e
  rw [send, Equiv.Perm.mul_apply, Rack.observe_cellShift, hush_obs] at o
  exact o

lemma vault_fst {x y : r.Cell u} (e : x.1 = y.1) :
    (vault h U w x).1 = (vault h U w y).1 := by
  simp [vault_apply, swing, flex, send, tick, e]

variable {h U w}

lemma code_also (good : Unravels h U w) (v x) :
    Also (code h U w v x) (sw h (warp a w x)) := by
  let a₀ := advance (thread a (onCord U v))
  obtain ⟨x,rfl⟩ := a₀.surjective x
  have cancel : a₀⁻¹ (a₀ x) = x := a₀.left_inv x
  dsimp only [a₀] at cancel ⊢
  simp only [code,Equiv.Perm.mul_apply,cancel]
  exact sw_warp_send good v x

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
