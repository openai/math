module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Band

/-!
# A single stave

We track the missing reach on a belt across depth-lowering. Each print
controls an increment in the missing reach, with the direction depending
on the offset from print time to increment time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal
open scoped BigOperators
variable {d : ℕ} {o : Order d}

/-- A jet-width limb with current reading. -/
structure Staff (o : Order d) where
  α : Type
  [lat : Lattice α]
  [bd : BoundedOrder α]
  [ra : Ranked α]
  [lo : Lowers α]
  j : JetWidth d o.L o.h α
  unit : j.u = o.u
  a : α

attribute [instance] Staff.lat Staff.bd Staff.ra Staff.lo

namespace Staff

variable (x : Staff o)

abbrev J := x.j.J

lemma sink (a : x.α) : lower o.h a = ⊥ :=
  le_bot_iff.mp ((lower_mono o.h le_top).trans_eq x.j.lower_eq)

lemma clip_J {p t : ℝ} (hp : 0 ≤ p) (hl : p ≤ o.L) (ht : 0 ≤ t) (hh : t ≤ o.h) :
    clip (x.J p) ⊥ t = t * o.mass p := by
  rw [x.j.clip_eq hp hl ht hh, x.unit]; rfl

lemma J_zero : x.J 0 = ⊥ := by
  have h := x.clip_J le_rfl o.L_pos.le o.width.le le_rfl
  rw [clip, x.sink, gap_self, sub_zero, o.mass_zero, mul_zero, gap_eq_zero] at h
  exact le_bot_iff.mp h

def low : x.α := x.a ⊓ x.J o.b

def price (p : ℝ) : ℝ := gap (x.J p) x.a

lemma price_zero : x.price 0 = 0 := by
  rw [price, x.J_zero, gap_eq_zero]
  exact bot_le

def lowerAt (i : ℕ) (a : x.α) := lower (o.t i) a

lemma drops (a : x.α) (i : ℕ) : x.lowerAt (i+1) a ≤ x.lowerAt i a :=
  lower_anti (o.strict_t.monotone (Nat.le_succ _)) _

def flux (a : x.α) (i : ℕ) :=
  gap (x.lowerAt i a) (x.lowerAt (i+1) a)

lemma flux_clip (a : x.α) (i : ℕ) :
    x.flux a i = clip (x.lowerAt i a) ⊥ o.step := by
  rw [clip_eq_gap, sup_bot_eq, lowerAt, ← lower_add o.step_pos.le (o.t_nonneg i),
    add_comm, ← o.t_succ]
  rfl

lemma flux_mono {a c : x.α} (h : a ≤ c) (i : ℕ) : x.flux a i ≤ x.flux c i := by
  rw [x.flux_clip, x.flux_clip]
  exact clip_mono_left (lower_mono _ h) _ _

lemma flux_rk (a : x.α) (i : ℕ) :
    x.flux a i = rk (x.lowerAt i a) - rk (x.lowerAt (i+1) a) := by
  rw [flux, gap, inf_eq_right.mpr (x.drops ..)]

lemma flux_J {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ o.L) {i : ℕ} (hi : i < o.n) :
    x.flux (x.J p) i = o.step * o.mass p := by
  have h (j) (hj : j ≤ o.n) := x.clip_J hp hl (o.t_nonneg j) (o.t_le hj)
  simp only [clip, gap, inf_bot_eq] at h
  rw [x.flux_rk, lowerAt, lowerAt]
  have q := congrArg (· * o.mass p) (o.t_succ i)
  linarith [h i hi.le, h (i+1) hi]

lemma flux_sum (a : x.α) : ∑ i ∈ Finset.range o.n, x.flux a i = rk a - rk (⊥ : x.α) := by
  simp only [x.flux_rk]
  rw [Finset.sum_range_sub' (fun i => rk (x.lowerAt i a)), lowerAt, lowerAt,
    o.t_zero, lower_zero, o.t_n, x.sink]

variable (b : Belt o)

def notch := (x.a ⊔ x.J b.l) ⊓ x.J b.r

lemma lower_notch : x.J b.l ≤ x.notch b :=
  le_inf le_sup_right (x.j.mono b.lr.le)

def residual (i : ℕ) :=
  x.flux (x.J b.r) i - x.flux (x.notch b) i

lemma residual_nonneg (i) : 0 ≤ x.residual b i :=
  sub_nonneg.mpr (x.flux_mono inf_le_right _)

lemma residual_le {i} (hi : i < o.n) : x.residual b i ≤ o.step * b.mass := by
  rw [b.mass_eq, mul_sub, ← x.flux_J b.first (b.lr.le.trans b.le) hi,
    ← x.flux_J b.pos.le b.le hi]
  exact sub_le_sub le_rfl (x.flux_mono (x.lower_notch b) _)

lemma residual_sum :
    ∑ i ∈ Finset.range o.n, x.residual b i = x.price b.r - x.price b.l := by
  simp only [residual, Finset.sum_sub_distrib, x.flux_sum, sub_sub_sub_cancel_right]
  rw [notch, inf_comm, ← gap, price, price, gap_eq, gap_eq, gap_eq]
  have h := x.j.mono b.lr.le
  rw [sup_comm x.a, ← sup_assoc, sup_eq_left.mpr h]
  abel

/-- Shot of the context (B=b.r) or the output (B=b.r+o.b). -/
def strip {B : ℝ} (hr : b.r ≤ B) (he : B ≤ o.L) (k : ℕ) (hk : k < o.n) : Shot x.j B where
  lo := b.l
  hi := b.r
  a := x.notch b
  focus := x.lowerAt k (x.notch b)
  t := o.t k
  t' := o.t (k+1)
  B_pos := b.pos.trans_le hr
  lo_nonneg := b.first
  lo_hi := b.lr.le
  hi_le := hr
  B_le := he
  t_nonneg := o.t_nonneg _
  lt := o.strict_t (Nat.lt_succ_self k)
  t'_le := o.t_le hk
  lo_a := x.lower_notch b
  a_hi := inf_le_right
  agree := inf_eq_left.mpr ((lower_le _ _).trans (inf_le_right.trans (x.j.mono hr)))

/-- Shot of the parameter. -/
def nib : Shot x.j o.b where
  lo := 0
  hi := o.b
  a := x.low
  focus := x.lowerAt 1 x.low
  t := o.t 1
  t' := o.t 2
  B_pos := o.b_pos
  lo_nonneg := le_rfl
  lo_hi := o.b_pos.le
  hi_le := le_rfl
  B_le := o.b_le.trans o.C_le
  t_nonneg := o.t_nonneg _
  lt := o.strict_t (Nat.lt_succ_self 1)
  t'_le := o.t_le (by have := o.four_le; omega)
  lo_a := x.J_zero.le.trans bot_le
  a_hi := inf_le_right
  agree := inf_eq_left.mpr ((lower_le _ _).trans inf_le_right)

open MeasureTheory

variable {ι : Type} [Fintype ι] {p : (ι → ℝ) → ℝ}
  {x b}

lemma prior {B : ℝ} {hr : b.r ≤ B} {he : B ≤ o.L} {i : ℕ} {hi}
    (h : Print (x.strip b hr he (i+1) hi) p) :
    x.residual b i ≤ o.step * (o.u * (vol d b.r - ∫ v, p v)) := by
  rw [residual, x.flux_J b.pos.le b.le (by omega), Order.mass, mul_sub, mul_sub]
  apply sub_le_sub le_rfl
  have h' := h.upper_bound (o.t_nonneg i) (o.strict_t.monotone (Nat.le_succ i))
  rw [show (x.strip b hr he (i+1) hi).t - o.t i = o.step by
      change o.t (i + 1) - _ = _; rw [o.t_succ]; abel,
    x.unit] at h'
  exact h'

lemma after {B : ℝ} {hr : b.r ≤ B} {he : B ≤ o.L} {k : ℕ} {hk}
    (h : Print (x.strip b hr he k hk) p) (hi : k + 1 < o.n) :
    o.step * (o.u * (vol d b.r - ∫ v, p v)) ≤ x.residual b (k+1) := by
  rw [residual, x.flux_J b.pos.le b.le hi, Order.mass, mul_sub, mul_sub]
  apply sub_le_sub le_rfl
  rw [x.flux_clip, ← x.unit]
  exact h.lower_bound _ o.step_pos

lemma nib_limit (h : Print x.nib p) (hcost : gap x.low ⊥ ≤ o.thresh) :
    (∫ v, p v) ≤ o.margin / 2 * vol d (o.tip * o.b) := by
  apply le_of_mul_le_mul_left _ (mul_pos o.step_pos x.j.u_pos)
  have h' := h.upper_bound (le_refl 0) x.nib.t_nonneg
  rw [lower_zero, sub_zero, show x.nib.t = o.step by simp [nib, Order.t], x.unit] at h'
  rw [mul_assoc, mul_assoc, x.unit, ← o.step_thresh]
  exact (h'.trans (gap_anti_right bot_le _)).trans hcost

end Staff
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
