module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Geodesics
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.PairingBound
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice

/-!
# Squared distance on limit states

The pairing bound makes squared distance independent of representatives,
even when their distances are unbounded.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}

namespace StateFamily

@[simp] theorem sq_self (x : StateFamily B X) : sq x x = 0 := by simp [sq]

theorem sq_comm (x y : StateFamily B X) : sq x y = sq y x := by simp [sq, dist_comm]

theorem sq_ge_zero (x y : StateFamily B X) : 0 ≤ sq x y :=
  B.eval_nonneg (Eventually.of_forall fun _ => sq_nonneg _)

theorem sq_triangle (x y z : StateFamily B X) : sq x z ≤ 2 * (sq x y + sq y z) := by
  rw [← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2]
  simp only [sq, ← Scale.eval_add, ← Scale.eval_const_mul]
  refine B.eval_mono (Eventually.of_forall fun i => ?_)
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle (x i) (y i) (z i)) 2).trans ?_
  linear_combination sq_nonneg (dist (x i) (y i) - dist (y i) (z i))

theorem sq_trans {x y z : StateFamily B X} (h : sq x y = 0) (k : sq y z = 0) : sq x z = 0 :=
  le_antisymm (by simpa [h, k] using sq_triangle x y z) (sq_ge_zero x z)

theorem sq_pack (x x' : StateFamily B X) (y y' : StateFamily B Y) :
    sq (pack x y) (pack x' y') = sq x x' + sq y y' := by
  simp [sq, pack, Circuit.sq_pack, Scale.eval_add]

theorem sq_shift (x y : StateFamily B X) (s : ℝ) :
    sq (shift x s) y =
      sq x y + 2 * algebraMap ℝ _ s * (x.length - y.length) +
      algebraMap ℝ _ s ^ 2 * B.mass X := by
  simp [sq, shift, StateSpace.dist_shift_sq, length, ScaledFamily.mass, map_ofNat,
    Scale.eval_add, Scale.eval_sub, Scale.eval_const_mul]

@[simp] theorem sq_shift_shift (x y : StateFamily B X) (s : ℝ) :
    sq (shift x s) (shift y s) = sq x y := by simp [sq, shift]

theorem sq_geo (z x y : StateFamily B X) (t : I) :
    sq z (geo x y t) ≤
      (1 - algebraMap ℝ _ t) * sq z x + algebraMap ℝ _ t * sq z y -
      (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * sq x y := by
  simpa only [sq, geo, Scale.eval_add, Scale.eval_sub, Scale.eval_const_mul, map_sub,
    map_one, map_mul] using
    B.eval_mono (Eventually.of_forall fun i => CAT.cn (x i) (y i) t (z i))

theorem sq_geo_time (x y : StateFamily B X) (s t : I) :
    sq (geo x y s) (geo x y t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * sq x y := by
  simp [sq, geo, mul_pow, Subtype.dist_eq, Real.dist_eq, Scale.eval_const_mul]

variable [∀ i, Alphabet (X i)]

variable (B X) in
theorem sq_anchor (s t : ℝ) :
    sq (anchor B X s) (anchor B X t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * B.mass X := by
  simp [sq, anchor, ScaledFamily.mass, StateSpace.dist_anchor_sq, Scale.eval_const_mul]

variable [∀ i, AddCommGroup (X i)] [StateSpace.Facts]
variable {l u : ℝ} {x y z : StateFamily B X}

theorem Caps.pairing_le (hz : Caps l u z) (x y : StateFamily B X) :
    sq y z + sq x (anchor B X l) ≤
      sq x z + sq y (anchor B X l) + 2 * algebraMap ℝ _ (u-l) * D x y := by
  rw [← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_mul]
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono (hz.mono fun _ h => h.pairing_le ..)

theorem Caps.sq_dist_le (hz : Caps l u z) (x : StateFamily B X) (hy : Caps l u y) :
    sq y z + sq x y ≤
      sq x z + 2 * algebraMap ℝ _ (u-l) * (D x y + D y x) := by
  rw [← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_mul]
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hz.and hy).mono fun _ h => h.1.sq_dist_le _ h.2)

theorem Caps.sq_le (hx : Caps l u x) (hy : Caps l u y) :
    sq x y ≤ algebraMap ℝ _ (u-l) * (D x y + D y x) := by
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hx.and hy).mono fun _ h => h.2.dist_via_D h.1)

theorem Equivalent.pairing (h : x.Equivalent y) (hz : Caps l u z) :
    sq y z + sq x (anchor B X l) =
      sq x z + sq y (anchor B X l) := by
  apply le_antisymm
  · simpa [h.le] using hz.pairing_le x y
  · simpa [h.ge] using hz.pairing_le y x

theorem Equivalent.sq_eq_add (h : x.Equivalent y) (hy : y.Bounded) (hz : z.Bounded) :
    sq x z = sq x y + sq y z := by
  obtain ⟨_, _, hy, hz⟩ := hy.pair hz
  have e := h.pairing hy
  rw [sq_self] at e
  linear_combination e - h.pairing hz

theorem Equivalent.sq_zero (h : x.Equivalent y) (hx : x.Bounded) (hy : y.Bounded) : sq x y = 0 := by
  have e := h.sq_eq_add hy hx
  rw [sq_self, sq_comm y x] at e
  linear_combination -e / 2

theorem Equivalent.sq_left (h : x.Equivalent y) (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) :
    sq x z = sq y z := by
  rw [h.sq_eq_add hy hz, h.sq_zero hx hy, zero_add]

theorem Represents.sq_eq {a b : LimitState B X} (hx : x.Represents a) (hy : y.Represents b) :
    sq x y = LimitState.sq a b := by
  rw [(hx.equivalent a.represents).sq_left hx.live.bounded a.live_rep.bounded hy.live.bounded,
    sq_comm, (hy.equivalent b.represents).sq_left hy.live.bounded b.live_rep.bounded a.live_rep.bounded,
    sq_comm, LimitState.sq_rep]

end StateFamily

namespace LimitState

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

@[simp] theorem sq_self (a : LimitState B X) : sq a a = 0 := StateFamily.sq_self _

theorem sq_comm (a b : LimitState B X) : sq a b = sq b a := StateFamily.sq_comm ..

theorem sq_ge_zero (a b : LimitState B X) : 0 ≤ sq a b := StateFamily.sq_ge_zero ..

theorem sq_triangle (a b c : LimitState B X) : sq a c ≤ 2 * (sq a b + sq b c) :=
  StateFamily.sq_triangle ..

theorem sq_trans {a b c : LimitState B X} (h : sq a b = 0) (k : sq b c = 0) : sq a c = 0 :=
  StateFamily.sq_trans h k

variable (B X) in
theorem sq_anchor (s t : ℝ) :
    sq (anchor B X s) (anchor B X t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * B.mass X := by
  rw [← (StateFamily.represents_anchor B X s).sq_eq (StateFamily.represents_anchor B X t), StateFamily.sq_anchor]

theorem sq_pack (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (pack a b) (pack a' b') = sq a a' + sq b b' := by
  rw [← (a.represents.pack b.represents).sq_eq (a'.represents.pack b'.represents), StateFamily.sq_pack, sq_rep, sq_rep]

theorem sq_shift (a b : LimitState B X) (s : ℝ) :
    sq (shift a s) b =
      sq a b + 2 * algebraMap ℝ _ s * (a.length - b.length) +
      algebraMap ℝ _ s ^ 2 * B.mass X := by
  rw [← (a.represents.shift s).sq_eq b.represents, StateFamily.sq_shift, sq_rep,
    a.represents.length_eq, b.represents.length_eq]

@[simp] theorem sq_shift_shift (a b : LimitState B X) (s : ℝ) :
    sq (shift a s) (shift b s) = sq a b := by
  rw [← (a.represents.shift s).sq_eq (b.represents.shift s), StateFamily.sq_shift_shift, sq_rep]

theorem sq_geo (c a b : LimitState B X) (t : I) :
    sq c (geo a b t) ≤
      (1 - algebraMap ℝ _ t) * sq c a + algebraMap ℝ _ t * sq c b -
      (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * sq a b := by
  rw [← c.represents.sq_eq (a.represents.geo b.represents t)]
  exact StateFamily.sq_geo ..

theorem sq_geo_time (a b : LimitState B X) (s t : I) :
    sq (geo a b s) (geo a b t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * sq a b := by
  rw [← (a.represents.geo b.represents s).sq_eq (a.represents.geo b.represents t), StateFamily.sq_geo_time, sq_rep]

theorem sq_geo_left (a b : LimitState B X) (t : I) :
    sq (geo a b t) a = algebraMap ℝ _ t ^ 2 * sq a b := by
  simpa using sq_geo_time a b t 0

theorem sq_geo_right (a b : LimitState B X) (t : I) :
    sq (geo a b t) b = (1 - algebraMap ℝ _ t)^2 * sq a b := by
  rw [sq_comm]
  simpa using sq_geo_time a b 1 t

variable {l u : ℝ} {a b c : LimitState B X}

theorem Band.pairing_le (hc : Band l u c) (a b : LimitState B X) :
    sq b c + sq a (anchor B X l) ≤
      sq a c + sq b (anchor B X l) + 2 * algebraMap ℝ _ (u-l) * D a b := by
  obtain ⟨z, sz, hz⟩ := hc.exists_rep
  have s := StateFamily.represents_anchor B X l
  simpa only [a.represents.sq_eq sz, b.represents.sq_eq sz, a.represents.sq_eq s, b.represents.sq_eq s,
    a.represents.D_eq b.represents] using hz.pairing_le a.rep b.rep

theorem Band.sq_le (ha : Band l u a) (hb : Band l u b) :
    sq a b ≤ algebraMap ℝ _ (u-l) * (D a b + D b a) := by
  obtain ⟨_, sx, hx⟩ := ha.exists_rep
  obtain ⟨_, sy, hy⟩ := hb.exists_rep
  simpa only [sx.sq_eq sy, sx.D_eq sy, sy.D_eq sx] using hx.sq_le hy
