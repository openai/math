module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Narrow
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# Digit indexing on a macroscopic band

Shared notation for *Arithmetic estimates* and *p-adic Schanuel* (both radices). The height K is a real ≥2,
e.g. an integer, tending to infinity. Scale weight is 1/log K. We use
`Trace` to supply this convention for a scale.
We usually convert from macro coordinates to digit positions by multiplying
by log K / log(radix) and rounding down (`Digit.place`). Also, `Box`
expresses limits of endpoints in macroscopic units, accommodating o(log K)
changes of the positions (in particular any bounded rounding).

Following *Arithmetic estimates*; credits inherited, notably reusing OAI.NumberTheory.Transcendence.PeriodRelations.Schanuel's LogScale and Scale.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace PeriodBounds

variable [Digit] {α : Type*} {U : Ultrafilter α}

namespace Digit

def index (x : ℝ) := ⌊x / Real.log val⌋

def place (K : LogScale U) (x : ℝ) (i : α) :=
  index (x * Real.log (K.height i))

lemma log_base_pos : 0 < Real.log val :=
  Real.log_pos (by exact_mod_cast prime.one_lt)

lemma index_mono : Monotone index :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h log_base_pos.le)

lemma le_index_iff {j : ℤ} {x} : j ≤ index x ↔ j * Real.log val ≤ x :=
  Int.le_floor.trans (le_div_iff₀ log_base_pos)

lemma index_lt_iff {j : ℤ} {x} : index x < j ↔ x < j * Real.log val :=
  lt_iff_lt_of_le_iff_le le_index_iff

lemma index_lower (x) : index x * Real.log val ≤ x :=
  le_index_iff.mp le_rfl

lemma index_upper (x) : x < index x * Real.log val + Real.log val := by
  simpa [add_mul] using index_lt_iff.mp (lt_add_one (index x))

lemma log_tick_eq (j) : Real.log (tick j) = j * Real.log val :=
  Real.log_zpow ..

lemma tick_index (x) : tick (index x) ≤ Real.exp x := by
  rw [← Real.log_le_iff_le_exp (tick_pos _), log_tick_eq, ← le_index_iff]

lemma tick_index_next (x) : Real.exp x < tick (index x) * val := by
  rw [← tick_one, ← tick_add, ← Real.lt_log_iff_exp_lt (tick_pos _), log_tick_eq,
    ← index_lt_iff]
  exact lt_add_one _

lemma index_shift (x) (j : ℤ) :
    index (x + j * Real.log val) = index x + j := by
  rw [index, add_div, mul_div_cancel_right₀ _ log_base_pos.ne', Int.floor_add_intCast]
  rfl

@[simp] lemma index_zero : index 0 = 0 := by simp [index]

@[simp] lemma place_zero (K : LogScale U) (i) : place K 0 i = 0 := by simp [place]

end Digit

def Region.macro (K : LogScale U) (l u : ℝ) (i : α) : Region :=
  ⟨Digit.place K l i, max (Digit.place K l i) (Digit.place K u i), le_max_left ..⟩

@[simp] lemma Region.macro_lo (K : LogScale U) (l u : ℝ) (i : α) :
    (Region.macro K l u i).lo = Digit.place K l i := rfl

end PeriodBounds

end OAI.NumberTheory.Transcendence

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence Schanuel.MovingFlags PeriodBounds

variable {α : Type*} (S : Scale α)

/-- Match the scale to a height. -/
structure Trace (K : LogScale S.U) : Prop where
  large (i) : 2 ≤ K.height i
  weight (i) : S.weight i = (Real.log (K.height i))⁻¹

namespace Trace

variable {S} {K : LogScale S.U} (h : S.Trace K)
include h

lemma one_lt (i) : 1 < K.height i := one_lt_two.trans_le (h.large i)

lemma pos (i) : 0 < K.height i := zero_lt_one.trans (h.one_lt i)

lemma log_pos (i) : 0 < Real.log (K.height i) := Real.log_pos (h.one_lt i)

lemma weight_pos (i) : 0 < S.weight i := by
  rw [h.weight]; exact inv_pos.mpr (h.log_pos _)

lemma weight_log (i) : S.weight i * Real.log (K.height i) = 1 := by
  rw [h.weight]; exact inv_mul_cancel₀ (h.log_pos i).ne'

lemma weight_tendsto : Tendsto S.weight S.U (𝓝 0) :=
  (K.log.grows.inv_tendsto_atTop).congr (fun _ => (h.weight _).symm)

lemma place_mono [PeriodBounds.Digit] {x y} (e : x ≤ y) (i) :
    Digit.place K x i ≤ Digit.place K y i :=
  Digit.index_mono (mul_le_mul_of_nonneg_right e (h.log_pos i).le)

lemma macro_hi [PeriodBounds.Digit] {l u} (le : l ≤ u) (i) :
    (Region.macro K l u i).hi = Digit.place K u i :=
  max_eq_right (h.place_mono le _)

end Trace

variable [PeriodBounds.Digit]

/-- Positioning a digit on the macroscopic scale. -/
def AtDigit (j : α → ℤ) (x : ℝ) : Prop :=
  Tendsto (fun i => S.weight i * (j i * Real.log Digit.val)) S.U (𝓝 x)

/-- Band endpoints have specified limiting positions. -/
structure Box (J : α → Region) (l u : ℝ) : Prop where
  lo : S.AtDigit (fun i => (J i).lo) l
  hi : S.AtDigit (fun i => (J i).hi) u

variable {S} {j k : α → ℤ} {x y : ℝ}

namespace AtDigit

lemma add (h : S.AtDigit j x) (g : S.AtDigit k y) :
    S.AtDigit (fun i => j i + k i) (x + y) := by
  simpa only [AtDigit, Int.cast_add, add_mul, mul_add] using Tendsto.add h g

lemma sub (h : S.AtDigit j x) (g : S.AtDigit k y) :
    S.AtDigit (fun i => j i - k i) (x - y) := by
  simpa only [AtDigit, Int.cast_sub, sub_mul, mul_sub] using Tendsto.sub h g

lemma mono (h : S.AtDigit j x) (g : S.AtDigit k y)
    (e : ∀ᶠ i in S.U, j i ≤ k i) : x ≤ y :=
  le_of_tendsto_of_tendsto h g <| e.mono fun i hi =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hi)
      Digit.log_base_pos.le) (S.nonneg i)

lemma lt (h : S.AtDigit j x) (g : S.AtDigit k y) (e : x < y) :
    ∀ᶠ i in S.U, j i < k i :=
  by_contra fun n => e.not_ge <| g.mono h (by simpa using n)

lemma max (h : S.AtDigit j x) (g : S.AtDigit k y) :
    S.AtDigit (fun i => max (j i) (k i)) (max x y) :=
  (Tendsto.max h g).congr fun i => by
    rw [Int.cast_max, max_mul_of_nonneg _ _ Digit.log_base_pos.le, mul_max_of_nonneg _ _ (S.nonneg i)]

lemma min (h : S.AtDigit j x) (g : S.AtDigit k y) :
    S.AtDigit (fun i => min (j i) (k i)) (min x y) :=
  (Tendsto.min h g).congr fun i => by
    rw [Int.cast_min, min_mul_of_nonneg _ _ Digit.log_base_pos.le, mul_min_of_nonneg _ _ (S.nonneg i)]

lemma index (w : Tendsto S.weight S.U (𝓝 0))
    {z : α → ℝ} (h : Tendsto (fun i => S.weight i * z i) S.U (𝓝 x)) :
    S.AtDigit (fun i => Digit.index (z i)) x := by
  have lower : Tendsto (fun i => S.weight i * (z i - Real.log Digit.val)) S.U (𝓝 x) := by
    simp_rw [mul_sub]
    simpa using h.sub (w.mul_const (Real.log Digit.val))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower h
    (fun i => mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (Digit.index_upper _).le) (S.nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (Digit.index_lower _) (S.nonneg _))

end AtDigit

lemma Trace.place_at {K : LogScale S.U} (h : S.Trace K) (x) : S.AtDigit (Digit.place K x) x :=
  AtDigit.index h.weight_tendsto (tendsto_const_nhds.congr fun i => by rw [mul_left_comm, h.weight_log, mul_one])

variable {J L : α → Region} {l u : ℝ}

lemma Trace.macro_box {K : LogScale S.U} (h : S.Trace K) (le : l ≤ u) :
    S.Box (Region.macro K l u) l u where
  lo := h.place_at _
  hi := by simp_rw [h.macro_hi le]; exact h.place_at _

namespace Box

lemma le (e : S.Box J l u) : l ≤ u := e.lo.mono e.hi (Eventually.of_forall fun i => (J i).le)

lemma eventually_le (e : S.Box J l u) (g : S.Box L x y) (hx : x < l) (hy : u < y) :
    ∀ᶠ i in S.U, J i ≤ L i := by
  filter_upwards [g.lo.lt e.lo hx, e.hi.lt g.hi hy] with i hi gi
  exact ⟨hi.le, gi.le⟩

lemma low (e : S.Box J l u) (g : S.AtDigit j x) :
    S.Box (fun i => (J i).low (j i)) l (max l (min u x)) :=
  ⟨e.lo, e.lo.max (e.hi.min g)⟩

lemma high (e : S.Box J l u) (g : S.AtDigit j x) :
    S.Box (fun i => (J i).high (j i)) (max l (min u x)) u :=
  ⟨e.lo.max (e.hi.min g), e.hi⟩

lemma shift (e : S.Box J l u) (g : S.AtDigit j x) :
    S.Box (fun i => (J i).shift (j i)) (l + x) (u + x) :=
  ⟨e.lo.add g, e.hi.add g⟩

lemma sup (e : S.Box J l u) (g : S.Box L x y) :
    S.Box (fun i => J i ⊔ L i) (min l x) (max u y) :=
  ⟨e.lo.min g.lo, e.hi.max g.hi⟩

lemma tendsto_len (e : S.Box J l u) :
    Tendsto (fun i => S.weight i * ((J i).len * Real.log Digit.val)) S.U (𝓝 (u - l)) :=
  Tendsto.congr (fun i => by dsimp only; rw [← (J i).len_int, Int.cast_natCast]) (e.hi.sub e.lo)

lemma tendsto_word (e : S.Box J l u) :
    Tendsto (fun i => S.weight i * width (Word (J i))) S.U (𝓝 (u - l)) := by
  simp_rw [Word, DigitRing.width_eq]
  exact e.tendsto_len

lemma narrow_word (e : S.Box J l u) : S.Narrow (fun i => Word (J i)) :=
  S.narrow_of_tendsto e.tendsto_word

lemma span_word (e : S.Box J l u) : S.span (fun i => Word (J i)) = u - l := by
  let := e.narrow_word
  exact tendsto_nhds_unique (S.tendsto_span _) e.tendsto_word

variable (I : Type) [Finite I]

lemma tendsto_all (e : S.Box J l u) :
    Tendsto (fun i => S.weight i * width (Labels ((J i).all I))) S.U
      (𝓝 (Nat.card I * (u - l))) :=
  (e.tendsto_len.const_mul _).congr fun i => by rw [width_all, mul_left_comm, mul_assoc]

lemma narrow (e : S.Box J l u) : S.Narrow (fun i => Labels ((J i).all I)) :=
  S.narrow_of_tendsto (e.tendsto_all I)

lemma span_all (e : S.Box J l u) :
    S.span (fun i => Labels ((J i).all I)) = Nat.card I * (u - l) := by
  let := e.narrow I
  exact tendsto_nhds_unique (S.tendsto_span _) (e.tendsto_all I)

end Box

end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence

open Schanuel.MovingFlags

namespace PeriodBounds

namespace LimitStates.Scale
export OAI.Analysis.Scale (Trace AtDigit Box)
end LimitStates.Scale

variable {α : Type*} {U : Ultrafilter α} (K : LogScale U)

/-- Standard scale for height ≥ 2. Nonnegative even on small heights. -/
def asScale : LimitStates.Scale α :=
  ⟨U, fun i => max 0 (Real.log (K.height i))⁻¹, fun _ => le_max_left ..⟩

lemma trace_asScale (h : ∀ i, 2 ≤ K.height i) : (asScale K).Trace K where
  large := h
  weight i := max_eq_right <| inv_nonneg.mpr <| Real.log_nonneg (one_le_two.trans <| h i)

end PeriodBounds

end OAI.NumberTheory.Transcendence
