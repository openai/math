module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.State
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.ChordTranslation

/-!
# Products, translations and geodesics of limit states
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit CAT
open scoped Alphabet unitInterval

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}

@[expose] def pack (x : StateFamily B X) (y : StateFamily B Y) : StateFamily B (fun i => X i × Y i) :=
  fun i => x i ⊠ y i

@[expose] def shift (x : StateFamily B X) (s : ℝ) : StateFamily B X :=
  fun i => (B.arena i).shift (x i) s

@[expose] def geo (x y : StateFamily B X) (t : I) : StateFamily B X :=
  fun i => chord (x i) (y i) t

theorem length_pack (x : StateFamily B X) (y : StateFamily B Y) :
    length (pack x y) = length x + length y := by
  simp only [length, pack, StateSpace.length_pack, Scale.eval_add]

theorem length_shift (x : StateFamily B X) (s : ℝ) :
    length (shift x s) = length x + algebraMap ℝ _ s * B.mass X := by
  simp only [length, shift, StateSpace.length_shift, Scale.eval_add, ScaledFamily.mass, Scale.eval_const_mul]

theorem length_geo (x y : StateFamily B X) (t : I) :
    length (geo x y t) = (1 - algebraMap ℝ _ t) * length x + algebraMap ℝ _ t * length y := by
  simp only [length, geo, StateSpace.length_chord, Scale.eval_add, Scale.eval_const_mul,
    map_sub, map_one]

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]

theorem defect_pack (f : ∀ i, X i → Z i) (g : ∀ i, Y i → W i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) (w : StateFamily B W) :
    defect (fun i => Prod.map (f i) (g i)) (pack x y) (pack z w) =
      defect f x z + defect g y w := by
  simp only [defect, pack, StateSpace.defect_pack, Scale.eval_add]

theorem defect_shift (f : ∀ i, X i → Z i) (x : StateFamily B X) (z : StateFamily B Z) (s : ℝ) :
    defect f (shift x s) (shift z s) = defect f x z := by
  simp only [defect, shift, StateSpace.defect_shift]

theorem defect_geo (f : ∀ i, X i → Z i) (x x' : StateFamily B X) (z z' : StateFamily B Z) (t : I) :
    defect f (geo x x' t) (geo z z' t) ≤
      (1 - algebraMap ℝ _ t) * defect f x z + algebraMap ℝ _ t * defect f x' z' := by
  unfold defect
  rw [← map_one (algebraMap ℝ (RealGerm B.U)), ← map_sub, ← Scale.eval_const_mul,
    ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_chord ..)

theorem defect_geo_zero {f : ∀ i, X i → Z i} {x x' : StateFamily B X} {z z' : StateFamily B Z}
    (h : defect f x z = 0) (h' : defect f x' z' = 0) (t : I) :
    defect f (geo x x' t) (geo z z' t) = 0 :=
  le_antisymm (by simpa [h, h'] using defect_geo f x x' z z' t) (defect_nonneg ..)

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

theorem D_pack (x x' : StateFamily B X) (y y' : StateFamily B Y) :
    D (pack x y) (pack x' y') = D x x' + D y y' :=
  defect_pack (fun _ => id) (fun _ => id) _ _ _ _

theorem D_shift (x x' : StateFamily B X) (s : ℝ) :
    D (shift x s) (shift x' s) = D x x' :=
  defect_shift ..

theorem D_geo (x x' z z' : StateFamily B X) (t : I) :
    D (geo x x' t) (geo z z' t) ≤
      (1 - algebraMap ℝ _ t) * D x z + algebraMap ℝ _ t * D x' z' :=
  defect_geo ..

variable {x x' : StateFamily B X} {y y' : StateFamily B Y} {l u : ℝ}

theorem Caps.pack (hx : Caps l u x) (hy : Caps l u y) : Caps l u (pack x y) :=
  (hx.and hy).mono fun _ h => h.1.pack h.2

theorem Bounded.pack (hx : x.Bounded) (hy : y.Bounded) : (pack x y).Bounded := by
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  exact ⟨_, _, hx.pack hy⟩

theorem Equivalent.pack (hx : x.Equivalent x') (hy : y.Equivalent y') : (pack x y).Equivalent (pack x' y') where
  le := by rw [D_pack, hx.le, hy.le, add_zero]
  ge := by rw [D_pack, hx.ge, hy.ge, add_zero]

theorem Admissible.pack (hx : x.Admissible) (hy : y.Admissible) : (pack x y).Admissible where
  bounded := hx.bounded.pack hy.bounded
  self_id := (hx.equivalent.pack hy.equivalent).le
  self_neg := (defect_pack (fun _ a => -a) (fun _ b => -b) x y x y).trans
    (by rw [hx.self_neg, hy.self_neg, add_zero])

theorem Caps.shift (hx : Caps l u x) (s : ℝ) : Caps (l+s) (u+s) (shift x s) :=
  hx.mono fun _ h => h.shift s

theorem Bounded.shift (hx : x.Bounded) (s : ℝ) : (shift x s).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.shift s⟩

theorem Equivalent.shift (hx : x.Equivalent x') (s : ℝ) : (shift x s).Equivalent (shift x' s) where
  le := by rw [D_shift, hx.le]
  ge := by rw [D_shift, hx.ge]

theorem Admissible.shift (hx : x.Admissible) (s : ℝ) : (shift x s).Admissible where
  bounded := hx.bounded.shift s
  self_id := (hx.equivalent.shift s).le
  self_neg := (defect_shift ..).trans hx.self_neg

theorem Caps.geo (hx : Caps l u x) (hx' : Caps l u x') (t : I) :
    Caps l u (geo x x' t) :=
  (hx.and hx').mono fun _ h => h.1.chord h.2 t

theorem Bounded.geo (hx : x.Bounded) (hx' : x'.Bounded) (t : I) :
    (geo x x' t).Bounded := by
  obtain ⟨_, _, hx, hx'⟩ := hx.pair hx'
  exact ⟨_, _, hx.geo hx' t⟩

theorem Equivalent.geo {z z' : StateFamily B X} (hx : x.Equivalent x') (hz : z.Equivalent z') (t : I) :
    (geo x z t).Equivalent (geo x' z' t) :=
  ⟨defect_geo_zero hx.le hz.le t, defect_geo_zero hx.ge hz.ge t⟩

theorem Admissible.geo (hx : x.Admissible) (hx' : x'.Admissible) (t : I) : (geo x x' t).Admissible where
  bounded := hx.bounded.geo hx'.bounded t
  self_id := (hx.equivalent.geo hx'.equivalent t).le
  self_neg := defect_geo_zero hx.self_neg hx'.self_neg t

end StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

namespace LimitState

/-- Product of states (parallel registers). -/
def pack (a : LimitState B X) (b : LimitState B Y) : LimitState B (fun i => X i × Y i) :=
  (a.rep.pack b.rep).obj

/-- Central shift in temperature. -/
def shift (a : LimitState B X) (s : ℝ) :=
  (a.rep.shift s).obj

/-- Geodesic fraction t. -/
def geo (a b : LimitState B X) (t : I) :=
  (a.rep.geo b.rep t).obj

end LimitState

namespace StateFamily

variable {x x' : StateFamily B X} {y : StateFamily B Y} {a a' : LimitState B X} {b : LimitState B Y}

theorem Represents.pack (hx : x.Represents a) (hy : y.Represents b) :
    (pack x y).Represents (a.pack b) :=
  (a.live_rep.pack b.live_rep).represents.congr (hx.live.pack hy.live)
    ((hx.equivalent a.represents).pack (hy.equivalent b.represents))

theorem Represents.shift (hx : x.Represents a) (s : ℝ) :
    (shift x s).Represents (a.shift s) :=
  (a.live_rep.shift s).represents.congr (hx.live.shift s) ((hx.equivalent a.represents).shift s)

theorem Represents.geo (hx : x.Represents a) (hx' : x'.Represents a') (t : I) :
    (geo x x' t).Represents (a.geo a' t) :=
  (a.live_rep.geo a'.live_rep t).represents.congr (hx.live.geo hx'.live t)
    ((hx.equivalent a.represents).geo (hx'.equivalent a'.represents) t)

end StateFamily

namespace LimitState

theorem length_pack (a : LimitState B X) (b : LimitState B Y) :
    length (pack a b) = length a + length b := by
  rw [← (a.represents.pack b.represents).length_eq, StateFamily.length_pack, a.represents.length_eq, b.represents.length_eq]

theorem length_shift (a : LimitState B X) (s : ℝ) :
    length (shift a s) = length a + algebraMap ℝ _ s * B.mass X := by
  rw [← (a.represents.shift s).length_eq, StateFamily.length_shift, a.represents.length_eq]

theorem length_geo (a b : LimitState B X) (t : I) :
    length (geo a b t) = (1 - algebraMap ℝ _ t) * length a + algebraMap ℝ _ t * length b := by
  rw [← (a.represents.geo b.represents t).length_eq, StateFamily.length_geo, a.represents.length_eq, b.represents.length_eq]

theorem D_pack (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (pack a b) (pack a' b') = D a a' + D b b' := by
  rw [← (a.represents.pack b.represents).D_eq (a'.represents.pack b'.represents), StateFamily.D_pack,
    a.represents.D_eq a'.represents, b.represents.D_eq b'.represents]

@[simp] theorem D_shift (a b : LimitState B X) (s : ℝ) :
    D (shift a s) (shift b s) = D a b := by
  rw [← (a.represents.shift s).D_eq (b.represents.shift s), StateFamily.D_shift, a.represents.D_eq b.represents]

theorem D_geo (a a' b b' : LimitState B X) (t : I) :
    D (geo a a' t) (geo b b' t) ≤
      (1 - algebraMap ℝ _ t) * D a b + algebraMap ℝ _ t * D a' b' := by
  rw [← (a.represents.geo a'.represents t).D_eq (b.represents.geo b'.represents t),
    ← a.represents.D_eq b.represents, ← a'.represents.D_eq b'.represents]
  exact StateFamily.D_geo ..

section Pack

variable (B X Y) in
theorem pack_anchor (t : ℝ) :
    pack (anchor B X t) (anchor B Y t) = anchor B (fun i => X i × Y i) t :=
  ((StateFamily.represents_anchor B X t).pack (StateFamily.represents_anchor B Y t)).unique
    (StateFamily.represents_anchor B _ t) (funext fun i => ((B.arena i).anchor_prod ..).symm)

variable {a a' : LimitState B X} {b b' : LimitState B Y}

theorem pack_le_iff : pack a b ≤ pack a' b' ↔ a ≤ a' ∧ b ≤ b' := by
  rw [le_def, D_pack, add_eq_zero_iff_of_nonneg (D_nonneg ..) (D_nonneg ..), ← le_def, ← le_def]

theorem pack_mono (ha : a ≤ a') (hb : b ≤ b') : pack a b ≤ pack a' b' :=
  pack_le_iff.mpr ⟨ha, hb⟩

theorem pack_inj : pack a b = pack a' b' ↔ a = a' ∧ b = b' := by
  simp only [le_antisymm_iff, pack_le_iff]
  tauto

theorem band_pack {l u : ℝ} :
    Band l u (pack a b) ↔ Band l u a ∧ Band l u b := by
  constructor
  · rintro ⟨h, hl, hu⟩
    rw [← pack_anchor, pack_le_iff] at hl hu
    exact ⟨⟨h, hl.1, hu.1⟩, ⟨h, hl.2, hu.2⟩⟩
  · rintro ⟨ha, hb⟩
    refine ⟨ha.ordered, ?_, ?_⟩
    · rw [← pack_anchor]
      exact pack_mono ha.lower hb.lower
    · rw [← pack_anchor]
      exact pack_mono ha.upper hb.upper

theorem Band.pack {l u : ℝ} (ha : Band l u a) (hb : Band l u b) : Band l u (pack a b) :=
  band_pack.mpr ⟨ha, hb⟩

end Pack

@[simp] theorem shift_zero (a : LimitState B X) : shift a 0 = a :=
  (a.represents.shift 0).unique a.represents (funext fun i => (B.arena i).shift_zero ..)

theorem shift_shift (a : LimitState B X) (s t : ℝ) :
    shift (shift a s) t = shift a (s + t) :=
  ((a.represents.shift s).shift t).unique (a.represents.shift (s+t))
    (funext fun i => (B.arena i).shift_shift ..)

variable (B X) in
@[simp] theorem shift_anchor (s t : ℝ) :
    shift (anchor B X s) t = anchor B X (s+t) :=
  ((StateFamily.represents_anchor B X s).shift t).unique (StateFamily.represents_anchor B X (s+t))
    (funext fun i => (B.arena i).shift_anchor ..)

theorem shift_pack (a : LimitState B X) (b : LimitState B Y) (s : ℝ) :
    shift (pack a b) s = pack (shift a s) (shift b s) :=
  ((a.represents.pack b.represents).shift s).unique ((a.represents.shift s).pack (b.represents.shift s))
    (funext fun i => (B.arena i).shift_pack ..)

@[simp] theorem shift_neg_cancel (a : LimitState B X) (s : ℝ) : shift (shift a s) (-s) = a := by
  rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] theorem shift_neg_cancel' (a : LimitState B X) (s : ℝ) : shift (shift a (-s)) s = a := by
  rw [shift_shift, neg_add_cancel, shift_zero]

variable {a a' b b' : LimitState B X} {s t : ℝ}

@[simp] theorem shift_le_shift_iff : shift a s ≤ shift b s ↔ a ≤ b := by
  rw [le_def, D_shift, ← le_def]

theorem shift_le_iff : shift a s ≤ b ↔ a ≤ shift b (-s) := by
  rw [← shift_le_shift_iff (a := a) (s := s), shift_neg_cancel']

theorem le_shift_iff : a ≤ shift b s ↔ shift a (-s) ≤ b := by
  rw [shift_le_iff, neg_neg]

theorem shift_mono_left (h : a ≤ b) (s : ℝ) : shift a s ≤ shift b s :=
  shift_le_shift_iff.mpr h

theorem Band.shift {l u : ℝ} (h : Band l u a) (s : ℝ) : Band (l+s) (u+s) (shift a s) :=
  ⟨add_le_add_left h.ordered s,
    by rw [← shift_anchor, shift_le_shift_iff]; exact h.lower,
    by rw [← shift_anchor, shift_le_shift_iff]; exact h.upper⟩

@[simp] theorem geo_self (a : LimitState B X) (t : I) : geo a a t = a :=
  (a.represents.geo a.represents t).unique a.represents (funext fun _ => chord_same ..)

@[simp] theorem geo_zero (a b : LimitState B X) : geo a b 0 = a :=
  (a.represents.geo b.represents 0).unique a.represents (funext fun _ => chord_zero ..)

@[simp] theorem geo_one (a b : LimitState B X) : geo a b 1 = b :=
  (a.represents.geo b.represents 1).unique b.represents (funext fun _ => chord_one ..)

theorem geo_symm (a b : LimitState B X) (t : I) :
    geo b a (unitInterval.symm t) = geo a b t :=
  (b.represents.geo a.represents _).unique (a.represents.geo b.represents t) (funext fun _ => chord_symm ..)

theorem geo_shift (a b : LimitState B X) (u v : ℝ) (t : I) :
    geo (shift a u) (shift b v) t = shift (geo a b t) ((1 - t : ℝ) * u + t * v) :=
  ((a.represents.shift u).geo (b.represents.shift v) t).unique ((a.represents.geo b.represents t).shift _)
    (funext fun i => (B.arena i).chord_shift ..)

variable (B X) in
theorem geo_anchor (u v : ℝ) (t : I) :
    geo (anchor B X u) (anchor B X v) t = anchor B X ((1 - t : ℝ) * u + t * v) := by
  simpa using geo_shift (anchor B X 0) (anchor B X 0) u v t

theorem geo_pack (a a' : LimitState B X) (b b' : LimitState B Y) (t : I) :
    geo (pack a b) (pack a' b') t = pack (geo a a' t) (geo b b' t) :=
  ((a.represents.pack b.represents).geo (a'.represents.pack b'.represents) t).unique
    ((a.represents.geo a'.represents t).pack (b.represents.geo b'.represents t))
    (funext fun i => chord_pack (a.rep i) (a'.rep i) (b.rep i) (b'.rep i) t)

theorem geo_mono (h : a ≤ b) (h' : a' ≤ b') (t : I) :
    geo a a' t ≤ geo b b' t := by
  rw [le_def] at *
  exact le_antisymm (by simpa [h, h'] using D_geo a a' b b' t) (D_nonneg ..)

theorem le_geo (h : a ≤ b) (h' : a ≤ b') (t : I) : a ≤ geo b b' t := by
  simpa using geo_mono h h' t

theorem geo_le (h : a ≤ b) (h' : a' ≤ b) (t : I) : geo a a' t ≤ b := by
  simpa using geo_mono h h' t

theorem Band.geo {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (t : I) :
    Band l u (geo a b t) :=
  ⟨ha.ordered, le_geo ha.lower hb.lower _, geo_le ha.upper hb.upper _⟩

/-- Positive shifts dominate, by factoring big shifts through an anchor and
then using interpolation. -/
theorem le_shift (a : LimitState B X) (h : 0 ≤ s) : a ≤ shift a s := by
  obtain ⟨l, u, ha⟩ := a.exists_band
  let v := max (u - l + 1) s
  have hv : 0 < v := lt_of_lt_of_le (by linarith [ha.ordered]) (le_max_left ..)
  have hbig : a ≤ shift a v :=
    ha.upper.trans
      ((anchor_mono (by dsimp [v]; linarith [le_max_left (u-l+1) s])).trans (ha.shift v).lower)
  let t : I := ⟨s / v, div_nonneg h hv.le, (div_le_one hv).mpr (le_max_right ..)⟩
  have ht : (t:ℝ) * v = s := div_mul_cancel₀ _ hv.ne'

  have h0 : a ≤ shift a 0 := by simp
  have := le_geo h0 hbig t
  rwa [geo_shift, geo_self, mul_zero, zero_add, ht] at this

theorem shift_mono_right (a : LimitState B X) (h : s ≤ t) : shift a s ≤ shift a t := by
  rw [shift_le_iff, shift_shift]
  exact le_shift _ (sub_nonneg.mpr h)

theorem shift_mono (h : a ≤ b) (hs : s ≤ t) : shift a s ≤ shift b t :=
  (shift_mono_left h s).trans (shift_mono_right _ hs)

theorem shift_le (a : LimitState B X) (h : s ≤ 0) : shift a s ≤ a := by
  simpa using shift_mono_right a h

end LimitState
