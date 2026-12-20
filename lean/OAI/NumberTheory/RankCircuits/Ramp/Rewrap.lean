module

public import OAI.NumberTheory.RankCircuits.Ramp.Beacon
public import OAI.NumberTheory.RankCircuits.Marker.Move

/-!
Decoding under marker repainting.
If a marker measurement and underlying signal are both repainted
with the same public bits, noise is stirred by the marker block.
If only disclosed bits are used on the measurement, there is
also an error from undisclosed bits. Record the affine wrap law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

open Matrix

section Standard

variable {E : EC.Env} {r : Rack}

def relabel (u : EC.Job E) (p : r.Paint) (b : r.Bits E) : Equiv.Perm (r.Marks u) where
  toFun y := Rack.repaint p y b
  invFun y := Rack.repaint p⁻¹ y b
  left_inv y := by beta_reduce; rw [← Rack.repaint_mul,inv_mul_cancel,Rack.repaint_one]
  right_inv y := by beta_reduce; rw [← Rack.repaint_mul,mul_inv_cancel,Rack.repaint_one]

private theorem covers_affine {u : EC.Job E} (B : GL r.Marker ℤ)
    (z z' a : r.Marks u) (e : z' = stir B.val z + a)
    (er : r.Marker → ℝ) (h : ∀ i, Covers (a i) (er i)) :
    (∀ i, Covers (z' i)
      ((Frames.zm B.val *ᵥ (fun j => torLift (z j)) + er) i)) ∧
    ∀ i, Covers (z i)
      ((Frames.zm (B⁻¹).val *ᵥ ((fun j => torLift (z' j)) - er)) i) := by
  constructor
  · rw [e]
    intro i
    exact (covers_stir B.val (fun j => covers_lift (z j)) i).add (h i)
  · have d : z = stir (B⁻¹).val (z'-a) := by rw [e, add_sub_cancel_right, ← stir_mul]; simp
    rw [d]
    exact covers_stir (B⁻¹).val (fun j => (covers_lift (z' j)).sub (h j))

theorem covers_relabel {u : EC.Job E} (p : r.Paint)
    (x : r.Packet u) (b : r.Bits E) (y : r.Marks u) :
    let z := y - x.1
    let z' := relabel u p b y - (Rack.paintPacket u p x).1
    let er := Frames.zm p.delta *ᵥ (fun j => (b j).val - ((x.2.1 j).val : ℝ))
    (∀ i, Covers (z' i)
      ((Frames.zm p.bend.val *ᵥ (fun j => torLift (z j)) + er) i)) ∧
    ∀ i, Covers (z i)
      ((Frames.zm (p.bend⁻¹).val *ᵥ ((fun j => torLift (z' j)) - er)) i) := by
  refine covers_affine p.bend _ _
    (stir p.delta ((fun j => ((b j).val : ZMod u.d)) - fun j => ((x.2.1 j).val : ZMod u.d))) ?_ _
    (covers_stir _ ?_)
  · change Rack.repaint _ _ _ - Rack.repaint _ _ _ = _
    rw [Rack.repaint_eq,Rack.repaint_eq,map_sub,map_sub]
    abel
  · intro j
    exact Covers.sub ⟨(b j).val, by simp⟩ ⟨(x.2.1 j).val, by simp⟩

end Standard

variable (E : EC.Env) (g : Move) (b : Tile) (s : ℝˢ) (x : Packet E)

@[internal] def decoded : Bits E ⟶ᵢ HPerm (Marks E) :=
  ★[u:=job E](relabel u (g.paint b))

@[internal] def missing : Bit ⟶ᵢ ℝˢ :=
  opack fun j => (HZMod.val (glow E s x j) : ℝˢ)
    - HZMod.val (Igneous.bits x j)

@[internal] def haze : MVec :=
  hmvec (hzm (moveDelta g b)) (missing E s x)

theorem rewrap (y : Marks E) :
    let B := hzg (moveBend g b)
    let e := haze E g b s x
    let z := markResid E x y
    let z' := markResid E (movePacket E g b x) (decoded E g b (glow E s x) y)
    (∀ i, Wrap (z' i) ((hmvec (hm B) (unwind z) + e) i)) ∧
    ∀ i, Wrap (z i) (hmvec (hm B⁻¹) (unwind z' - e) i) := by
  dsimp only
  rw [← hzg_inv,hm_hzg,hm_hzg]
  standardize
  exact covers_relabel ..

end OAI.NumberTheory.RankCircuits.Ramp
