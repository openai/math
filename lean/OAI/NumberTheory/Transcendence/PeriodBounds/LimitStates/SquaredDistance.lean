module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Probe
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Lattice

/-!
# Squared distance descends

Even at unbounded distances. A consequence of the probe inequality.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : Batch ι} {X Y : ι → Type}

namespace Raw

@[simp] theorem sq_self (x : Raw B X) : sq x x = 0 := by simp [sq]

theorem sq_comm (x y : Raw B X) : sq x y = sq y x := by simp [sq, dist_comm]

theorem sq_ge_zero (x y : Raw B X) : 0 ≤ sq x y :=
  B.eval_nonneg (Eventually.of_forall fun _ => sq_nonneg _)

theorem sq_triangle (x y z : Raw B X) : sq x z ≤ 2 * (sq x y + sq y z) := by
  rw [← map_ofNat (algebraMap ℝ (Ht B.U)) 2]
  simp only [sq, ← Scale.eval_add, ← Scale.eval_const_mul]
  refine B.eval_mono (Eventually.of_forall fun i => ?_)
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle (x i) (y i) (z i)) 2).trans ?_
  linear_combination sq_nonneg (dist (x i) (y i) - dist (y i) (z i))

theorem sq_trans {x y z : Raw B X} (h : sq x y = 0) (k : sq y z = 0) : sq x z = 0 :=
  le_antisymm (by simpa [h, k] using sq_triangle x y z) (sq_ge_zero x z)

theorem sq_pack (x x' : Raw B X) (y y' : Raw B Y) :
    sq (pack x y) (pack x' y') = sq x x' + sq y y' := by
  simp [sq, pack, OAI.NumberTheory.Transcendence.Schanuel.Circuit.sq_pack, Scale.eval_add]

theorem sq_shift (x y : Raw B X) (s : ℝ) :
    sq (shift x s) y =
      sq x y + 2 * algebraMap ℝ _ s * (x.length - y.length) +
      algebraMap ℝ _ s ^ 2 * B.mass X := by
  simp [sq, shift, Arena.dist_shift_sq, length, Batch.mass, map_ofNat,
    Scale.eval_add, Scale.eval_sub, Scale.eval_const_mul]

@[simp] theorem sq_shift_shift (x y : Raw B X) (s : ℝ) :
    sq (shift x s) (shift y s) = sq x y := by simp [sq, shift]

theorem sq_geo (z x y : Raw B X) (t : I) :
    sq z (geo x y t) ≤
      (1 - algebraMap ℝ _ t) * sq z x + algebraMap ℝ _ t * sq z y -
      (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * sq x y := by
  simpa only [sq, geo, Scale.eval_add, Scale.eval_sub, Scale.eval_const_mul, map_sub,
    map_one, map_mul] using
    B.eval_mono (Eventually.of_forall fun i => OAI.NumberTheory.Transcendence.Schanuel.CAT.cn (x i) (y i) t (z i))

theorem sq_geo_time (x y : Raw B X) (s t : I) :
    sq (geo x y s) (geo x y t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * sq x y := by
  simp [sq, geo, mul_pow, Subtype.dist_eq, Real.dist_eq, Scale.eval_const_mul]

variable [∀ i, Alphabet (X i)]

variable (B X) in
theorem sq_anchor (s t : ℝ) :
    sq (anchor B X s) (anchor B X t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * B.mass X := by
  simp [sq, anchor, Batch.mass, Arena.dist_anchor_sq, Scale.eval_const_mul]

variable [∀ i, AddCommGroup (X i)] [Arena.Facts]
variable {l u : ℝ} {x y z : Raw B X}

theorem Caps.pairing_le (hz : Caps l u z) (x y : Raw B X) :
    sq y z + sq x (anchor B X l) ≤
      sq x z + sq y (anchor B X l) + 2 * algebraMap ℝ _ (u-l) * D x y := by
  rw [← map_ofNat (algebraMap ℝ (Ht B.U)) 2, ← map_mul]
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono (hz.mono fun _ h => h.pairing_le ..)

theorem Caps.sq_dist_le (hz : Caps l u z) (x : Raw B X) (hy : Caps l u y) :
    sq y z + sq x y ≤
      sq x z + 2 * algebraMap ℝ _ (u-l) * (D x y + D y x) := by
  rw [← map_ofNat (algebraMap ℝ (Ht B.U)) 2, ← map_mul]
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hz.and hy).mono fun _ h => h.1.sq_dist_le _ h.2)

theorem Caps.sq_le (hx : Caps l u x) (hy : Caps l u y) :
    sq x y ≤ algebraMap ℝ _ (u-l) * (D x y + D y x) := by
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hx.and hy).mono fun _ h => h.2.dist_via_D h.1)

theorem Tie.pairing (h : x.Tie y) (hz : Caps l u z) :
    sq y z + sq x (anchor B X l) =
      sq x z + sq y (anchor B X l) := by
  apply le_antisymm
  · simpa [h.le] using hz.pairing_le x y
  · simpa [h.ge] using hz.pairing_le y x

theorem Tie.py (h : x.Tie y) (hy : y.Bounded) (hz : z.Bounded) :
    sq x z = sq x y + sq y z := by
  obtain ⟨_, _, hy, hz⟩ := hy.pair hz
  have e := h.pairing hy
  rw [sq_self] at e
  linear_combination e - h.pairing hz

theorem Tie.sq_zero (h : x.Tie y) (hx : x.Bounded) (hy : y.Bounded) : sq x y = 0 := by
  have e := h.py hy hx
  rw [sq_self, sq_comm y x] at e
  linear_combination -e / 2

theorem Tie.sq_left (h : x.Tie y) (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) :
    sq x z = sq y z := by
  rw [h.py hy hz, h.sq_zero hx hy, zero_add]

theorem Shows.sq_eq {a b : Obj B X} (hx : x.Shows a) (hy : y.Shows b) :
    sq x y = Obj.sq a b := by
  rw [(hx.tie a.shows).sq_left hx.live.bounded a.live_rep.bounded hy.live.bounded,
    sq_comm, (hy.tie b.shows).sq_left hy.live.bounded b.live_rep.bounded a.live_rep.bounded,
    sq_comm, Obj.sq_rep]

end Raw

namespace Obj

variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

@[simp] theorem sq_self (a : Obj B X) : sq a a = 0 := Raw.sq_self _

theorem sq_comm (a b : Obj B X) : sq a b = sq b a := Raw.sq_comm ..

theorem sq_ge_zero (a b : Obj B X) : 0 ≤ sq a b := Raw.sq_ge_zero ..

theorem sq_triangle (a b c : Obj B X) : sq a c ≤ 2 * (sq a b + sq b c) :=
  Raw.sq_triangle ..

theorem sq_trans {a b c : Obj B X} (h : sq a b = 0) (k : sq b c = 0) : sq a c = 0 :=
  Raw.sq_trans h k

variable (B X) in
theorem sq_anchor (s t : ℝ) :
    sq (anchor B X s) (anchor B X t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * B.mass X := by
  rw [← (Raw.shows_anchor B X s).sq_eq (Raw.shows_anchor B X t), Raw.sq_anchor]

theorem sq_pack (a a' : Obj B X) (b b' : Obj B Y) :
    sq (pack a b) (pack a' b') = sq a a' + sq b b' := by
  rw [← (a.shows.pack b.shows).sq_eq (a'.shows.pack b'.shows), Raw.sq_pack, sq_rep, sq_rep]

theorem sq_shift (a b : Obj B X) (s : ℝ) :
    sq (shift a s) b =
      sq a b + 2 * algebraMap ℝ _ s * (a.length - b.length) +
      algebraMap ℝ _ s ^ 2 * B.mass X := by
  rw [← (a.shows.shift s).sq_eq b.shows, Raw.sq_shift, sq_rep,
    a.shows.length_eq, b.shows.length_eq]

@[simp] theorem sq_shift_shift (a b : Obj B X) (s : ℝ) :
    sq (shift a s) (shift b s) = sq a b := by
  rw [← (a.shows.shift s).sq_eq (b.shows.shift s), Raw.sq_shift_shift, sq_rep]

theorem sq_geo (c a b : Obj B X) (t : I) :
    sq c (geo a b t) ≤
      (1 - algebraMap ℝ _ t) * sq c a + algebraMap ℝ _ t * sq c b -
      (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * sq a b := by
  rw [← c.shows.sq_eq (a.shows.geo b.shows t)]
  exact Raw.sq_geo ..

theorem sq_geo_time (a b : Obj B X) (s t : I) :
    sq (geo a b s) (geo a b t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * sq a b := by
  rw [← (a.shows.geo b.shows s).sq_eq (a.shows.geo b.shows t), Raw.sq_geo_time, sq_rep]

theorem sq_geo_left (a b : Obj B X) (t : I) :
    sq (geo a b t) a = algebraMap ℝ _ t ^ 2 * sq a b := by
  simpa using sq_geo_time a b t 0

theorem sq_geo_right (a b : Obj B X) (t : I) :
    sq (geo a b t) b = (1 - algebraMap ℝ _ t)^2 * sq a b := by
  rw [sq_comm]
  simpa using sq_geo_time a b 1 t

variable {l u : ℝ} {a b c : Obj B X}

theorem Band.pairing_le (hc : Band l u c) (a b : Obj B X) :
    sq b c + sq a (anchor B X l) ≤
      sq a c + sq b (anchor B X l) + 2 * algebraMap ℝ _ (u-l) * D a b := by
  obtain ⟨z, sz, hz⟩ := hc.exists_rep
  have s := Raw.shows_anchor B X l
  simpa only [a.shows.sq_eq sz, b.shows.sq_eq sz, a.shows.sq_eq s, b.shows.sq_eq s,
    a.shows.D_eq b.shows] using hz.pairing_le a.rep b.rep

theorem Band.sq_le (ha : Band l u a) (hb : Band l u b) :
    sq a b ≤ algebraMap ℝ _ (u-l) * (D a b + D b a) := by
  obtain ⟨_, sx, hx⟩ := ha.exists_rep
  obtain ⟨_, sy, hy⟩ := hb.exists_rep
  simpa only [sx.sq_eq sy, sx.D_eq sy, sy.D_eq sx] using hx.sq_le hy
