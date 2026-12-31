module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Node
public import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.Linarith

/-!
# Abstract heat on the range skeleton

Both ordinary and slope heat (P4) operate by an
adjunction. We exploit exact closed loops in any pair of adjoint updates
to track the rank, velocity and slab along the skeleton.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Node Function

structure Heat (X : Type*) [PartialOrder X] where
  up : X → X
  down : X → X
  gc : GaloisConnection up down
  le_up (x) : x ≤ up x

namespace Heat

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y]
  (H : Heat X) (J : Heat Y) {x : X} {y : Y}

lemma gc_iter (n : ℕ) : GaloisConnection H.up^[n] H.down^[n] := by
  induction n with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih =>
    intro x y
    rw [iterate_succ_apply', iterate_succ_apply, H.gc, ih]

lemma up_mono : Monotone H.up := H.gc.monotone_l
lemma down_mono : Monotone H.down := H.gc.monotone_u

lemma down_le (x) : H.down x ≤ x :=
  (H.le_up _).trans (H.gc.l_u_le x)

@[simp] lemma up_bot [OrderBot X] : H.up ⊥ = ⊥ := H.gc.l_bot
@[simp] lemma down_top [OrderTop X] : H.down ⊤ = ⊤ := H.gc.u_top

@[simp] lemma up_top [OrderTop X] : H.up ⊤ = ⊤ := top_unique (H.le_up _)
@[simp] lemma down_bot [OrderBot X] : H.down ⊥ = ⊥ := bot_unique (H.down_le _)

lemma le_up_iter (n : ℕ) (x : X) : x ≤ H.up^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (H.le_up _)

lemma down_iter_le (n : ℕ) (x : X) : H.down^[n] x ≤ x :=
  (H.le_up_iter n _).trans ((H.gc_iter n).l_u_le x)

def run : Node → X → X
  | root, x => x
  | left w, x => H.down^[w.a + 1] (run w x)
  | right w, x => H.up^[w.b + 1] (run w x)

def base (w : Node) (x : X) : X := H.down^[w.a] (H.run w x)

/-- Recentered value (slab coordinate from 0 through `depth`). -/
def slab (w : Node) (i : ℕ) (x : X) : X := H.up^[i] (H.base w x)

@[simp] lemma run_root (x) : H.run root x = x := by rw [run]

lemma run_left (w : Node) (x) : H.run w.left x = H.down^[w.a + 1] (H.run w x) := by rw [run]
lemma run_right (w : Node) (x) : H.run w.right x = H.up^[w.b + 1] (H.run w x) := by rw [run]

lemma left_le (w : Node) (x) : H.run w.left x ≤ H.run w x := by
  rw [run_left]; exact H.down_iter_le _ _

lemma le_right (w : Node) (x) : H.run w x ≤ H.run w.right x := by
  rw [run_right]; exact H.le_up_iter _ _

structure Stable (R : X → Y → Prop) : Prop where
  up {x : X} {y : Y} : R x y → R (H.up x) (J.up y)
  down {x : X} {y : Y} : R x y → R (H.down x) (J.down y)

namespace Stable
variable {H J} {R : X → Y → Prop} (h : H.Stable J R)
include h

lemma up_iter (n : ℕ) (hxy : R x y) : R (H.up^[n] x) (J.up^[n] y) := by
  induction n with
  | zero => exact hxy
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact h.up ih

lemma down_iter (n : ℕ) (hxy : R x y) : R (H.down^[n] x) (J.down^[n] y) := by
  induction n with
  | zero => exact hxy
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact h.down ih

lemma run (w : Node) (hxy : R x y) : R (H.run w x) (J.run w y) := by
  induction w with
  | root => simpa using hxy
  | left w ih => rw [run_left, run_left]; exact h.down_iter _ ih
  | right w ih => rw [run_right, run_right]; exact h.up_iter _ ih

lemma base (w : Node) (hxy : R x y) : R (H.base w x) (J.base w y) :=
  h.down_iter _ (h.run w hxy)

lemma slab (w : Node) (i : ℕ) (hxy : R x y) : R (H.slab w i x) (J.slab w i y) :=
  h.up_iter _ (h.base w hxy)

end Stable

lemma stable_le : H.Stable H (· ≤ ·) := ⟨fun h => H.up_mono h, fun h => H.down_mono h⟩

lemma run_mono (w) : Monotone (H.run w) := fun _ _ => H.stable_le.run w
lemma base_mono (w) : Monotone (H.base w) := fun _ _ => H.stable_le.base w
lemma slab_mono (w i) : Monotone (H.slab w i) := fun _ _ => H.stable_le.slab w i

lemma run_induction (P : X → Prop) (hu : ∀ x, P x → P (H.up x))
    (hd : ∀ x, P x → P (H.down x)) (hx : P x) (w : Node) :
    P (H.run w x) := by
  have hs : H.Stable H (fun x _ => P x) := ⟨hu _, hd _⟩
  exact hs.run (y := x) w hx

@[simp] lemma run_bot [OrderBot X] (w) : H.run w ⊥ = ⊥ :=
  H.run_induction (· = ⊥) (by rintro _ rfl; simp) (by rintro _ rfl; simp) rfl w

@[simp] lemma run_top [OrderTop X] (w) : H.run w ⊤ = ⊤ :=
  H.run_induction (· = ⊤) (by rintro _ rfl; simp) (by rintro _ rfl; simp) rfl w

lemma run_range_up (w : Node) (x) : ∃ y, H.up^[w.a] y = H.run w x := by
  induction w with
  | root => exact ⟨x, by simp⟩
  | left w => exact ⟨H.run w.left x, by simp⟩
  | right w ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y, ?_⟩
    rw [right_a, run_right, ← hy, ← iterate_add_apply]
    rw [show w.depth + 1 = w.b + 1 + w.a by rw [← w.add]; omega]

lemma run_range_down (w : Node) (x) : ∃ y, H.down^[w.b] y = H.run w x := by
  induction w with
  | root => exact ⟨x, by simp⟩
  | right w => exact ⟨H.run w.right x, by simp⟩
  | left w ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y, ?_⟩
    rw [left_b, run_left, ← hy, ← iterate_add_apply]
    rw [show w.depth + 1 = w.a + 1 + w.b by rw [← w.add]; omega]

@[simp] lemma slab_zero (w) (x) : H.slab w 0 x = H.base w x := rfl

lemma slab_succ (w) (i : ℕ) (x) : H.slab w (i+1) x = H.up (H.slab w i x) :=
  iterate_succ_apply' _ _ _

lemma slab_a (w) (x) : H.slab w w.a x = H.run w x := by
  obtain ⟨y, hy⟩ := H.run_range_up w x
  rw [slab, base, ← hy, (H.gc_iter w.a).l_u_l_eq_l]

lemma down_base (w) (x) : H.down (H.base w x) = H.run w.left x := by
  rw [run_left, iterate_succ_apply', base]

lemma up_slab (w) (x) : H.up (H.slab w w.depth x) = H.run w.right x := by
  rw [run_right, ← H.slab_a w x, ← w.add, add_comm w.a, slab, slab,
    iterate_add_apply, iterate_succ_apply']

lemma base_range_down (w) (x) : ∃ y, H.down^[w.depth] y = H.base w x := by
  obtain ⟨y, hy⟩ := H.run_range_down w x
  exact ⟨y, by rw [← w.add, iterate_add_apply, hy, base]⟩

/-- Activity `v` upper bounds both one-step degree increments and the
updated activity lower bounds them. -/
structure Active (ρ v : X → ℝ) : Prop where
  nonneg (x : X) : 0 ≤ v x
  up (x : X) : ρ (H.up x) - ρ x ≤ v x
  down (x : X) : ρ x - ρ (H.down x) ≤ v x
  le_up (x : X) : v (H.up x) ≤ ρ (H.up x) - ρ x
  le_down (x : X) : v (H.down x) ≤ ρ x - ρ (H.down x)

namespace Active
variable {H} {ρ v : X → ℝ} (h : H.Active ρ v)
include h

lemma up_le (x : X) : v (H.up x) ≤ v x := (h.le_up x).trans (h.up x)
lemma down_le (x : X) : v (H.down x) ≤ v x := (h.le_down x).trans (h.down x)

lemma up_iter_le (n : ℕ) (x : X) : v (H.up^[n] x) ≤ v x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply']; exact (h.up_le _).trans ih

lemma down_iter_le (n : ℕ) (x : X) : v (H.down^[n] x) ≤ v x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply']; exact (h.down_le _).trans ih

lemma up_iter (n : ℕ) (x : X) : ρ (H.up^[n] x) - ρ x ≤ n * v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', Nat.cast_succ]
    linarith [h.up_iter_le n x, h.up (H.up^[n] x)]

lemma le_up_iter (n : ℕ) (x : X) : n * v (H.up^[n] x) ≤ ρ (H.up^[n] x) - ρ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', Nat.cast_succ]
    have := mul_le_mul_of_nonneg_left (h.up_le (H.up^[n] x)) (Nat.cast_nonneg (α := ℝ) n)
    linarith [h.le_up (H.up^[n] x)]

lemma left_le (w : Node) (x) : v (H.run w.left x) ≤ v (H.run w x) := by
  rw [run_left]; exact h.down_iter_le _ _

lemma right_le (w : Node) (x) : v (H.run w.right x) ≤ v (H.run w x) := by
  rw [run_right]; exact h.up_iter_le _ _

lemma run_le (w : Node) (x) : v (H.run w x) ≤ v x :=
  H.run_induction (fun y => v y ≤ v x) (fun _ => (h.up_le _).trans)
    (fun _ => (h.down_le _).trans) le_rfl w

lemma base_v (w : Node) (x) : v (H.base w x) = v (H.run w x) :=
  le_antisymm (h.down_iter_le w.a _) (by
    conv_lhs => rw [← H.slab_a]
    exact h.up_iter_le w.a _)

lemma slab_v (w : Node) {i : ℕ} (hi : i ≤ w.depth) (x) :
    v (H.slab w i x) = v (H.run w x) := by
  rw [← h.base_v w x]
  refine le_antisymm (h.up_iter_le i _) ?_
  let j := w.depth - i
  have he : H.down^[w.depth] (H.up^[j] (H.slab w i x)) = H.base w x := by
    obtain ⟨y, hy⟩ := H.base_range_down w x
    rw [slab, ← iterate_add_apply, show j+i=w.depth by omega, ← hy, (H.gc_iter _).u_l_u_eq_u]
  rw [← he]
  exact (h.down_iter_le _ _).trans (h.up_iter_le _ _)

lemma slab_degree (w : Node) {i : ℕ} (hi : i ≤ w.depth) (x) :
    ρ (H.slab w i x) - ρ (H.base w x) = i * v (H.run w x) :=
  le_antisymm (by rw [← h.base_v]; exact h.up_iter i _)
    (by rw [← h.slab_v w hi]; exact h.le_up_iter i _)

lemma run_degree (w : Node) (x) :
    ρ (H.run w x) - ρ (H.base w x) = w.a * v (H.run w x) := by
  simpa only [slab_a] using h.slab_degree w (i := w.a) (by rw [← w.add]; omega) x

lemma end_degree (w : Node) (x) :
    ρ (H.slab w w.depth x) - ρ (H.run w x) = w.b * v (H.run w x) := by
  linarith [h.slab_degree w le_rfl x, h.run_degree w x,
    congrArg (· * v (H.run w x)) w.add']

/-- The terminal degree change differs from an exact martingale
by at most the activity lost. -/
lemma error (w : Node) (x) :
    |ρ (H.run w x) - ρ x - integralV (fun u => v (H.run u x)) w| ≤ v x - v (H.run w x) := by
  rw [abs_le]
  induction w with
  | root => simp
  | left w ih =>
    rw [(integralV_moves _).left, ← down_base]
    constructor <;> linarith [h.base_v w x, h.run_degree w x,
      h.down (H.base w x), h.le_down (H.base w x)]
  | right w ih =>
    rw [(integralV_moves _).right, ← up_slab]
    constructor <;> linarith [h.slab_v w le_rfl x, h.end_degree w x,
      h.up (H.slab w w.depth x), h.le_up (H.slab w w.depth x)]

lemma moves (hu : ∀ x, ρ (H.up x) - ρ x = v x)
    (hd : ∀ x, ρ x - ρ (H.down x) = v x) (x : X) :
    Moves (fun w => ρ (H.run w x)) (fun w => v (H.run w x)) where
  left w := by
    rw [← down_base]
    linarith [h.base_v w x, h.run_degree w x, hd (H.base w x)]
  right w := by
    rw [← up_slab]
    linarith [h.slab_v w le_rfl x, h.end_degree w x, hu (H.slab w w.depth x)]

lemma div_const {c : ℝ} (hc : 0 ≤ c) :
    H.Active (fun x => ρ x / c) (fun x => v x / c) where
  nonneg x := div_nonneg (h.nonneg x) hc
  up x := by rw [← sub_div]; exact div_le_div_of_nonneg_right (h.up x) hc
  down x := by rw [← sub_div]; exact div_le_div_of_nonneg_right (h.down x) hc
  le_up x := by rw [← sub_div]; exact div_le_div_of_nonneg_right (h.le_up x) hc
  le_down x := by rw [← sub_div]; exact div_le_div_of_nonneg_right (h.le_down x) hc

end Active
end Heat
end OAI.NumberTheory.Langlands.LatticeModifications.Walk
