module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Shift

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet unitInterval

namespace Raw

variable {ι : Type*} {B : Batch ι} {X Y Z W : ι → Type}

@[expose] def pack (x : Raw B X) (y : Raw B Y) : Raw B (fun i => X i × Y i) :=
  fun i => x i ⊠ y i

@[expose] def shift (x : Raw B X) (s : ℝ) : Raw B X :=
  fun i => (B.arena i).shift (x i) s

@[expose] def geo (x y : Raw B X) (t : I) : Raw B X :=
  fun i => chord (x i) (y i) t

theorem length_pack (x : Raw B X) (y : Raw B Y) :
    length (pack x y) = length x + length y := by
  simp only [length, pack, Arena.length_pack, Scale.eval_add]

theorem length_shift (x : Raw B X) (s : ℝ) :
    length (shift x s) = length x + algebraMap ℝ _ s * B.mass X := by
  simp only [length, shift, Arena.length_shift, Scale.eval_add, Batch.mass, Scale.eval_const_mul]

theorem length_geo (x y : Raw B X) (t : I) :
    length (geo x y t) = (1 - algebraMap ℝ _ t) * length x + algebraMap ℝ _ t * length y := by
  simp only [length, geo, Arena.length_chord, Scale.eval_add, Scale.eval_const_mul,
    map_sub, map_one]

variable [Arena.Facts]
variable [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]

theorem defect_pack (f : ∀ i, X i → Z i) (g : ∀ i, Y i → W i)
    (x : Raw B X) (y : Raw B Y) (z : Raw B Z) (w : Raw B W) :
    defect (fun i => Prod.map (f i) (g i)) (pack x y) (pack z w) =
      defect f x z + defect g y w := by
  simp only [defect, pack, Arena.defect_pack, Scale.eval_add]

theorem defect_shift (f : ∀ i, X i → Z i) (x : Raw B X) (z : Raw B Z) (s : ℝ) :
    defect f (shift x s) (shift z s) = defect f x z := by
  simp only [defect, shift, Arena.defect_shift]

theorem defect_geo (f : ∀ i, X i → Z i) (x x' : Raw B X) (z z' : Raw B Z) (t : I) :
    defect f (geo x x' t) (geo z z' t) ≤
      (1 - algebraMap ℝ _ t) * defect f x z + algebraMap ℝ _ t * defect f x' z' := by
  unfold defect
  rw [← map_one (algebraMap ℝ (Ht B.U)), ← map_sub, ← Scale.eval_const_mul,
    ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => Arena.defect_chord ..)

theorem defect_geo_zero {f : ∀ i, X i → Z i} {x x' : Raw B X} {z z' : Raw B Z}
    (h : defect f x z = 0) (h' : defect f x' z' = 0) (t : I) :
    defect f (geo x x' t) (geo z z' t) = 0 :=
  le_antisymm (by simpa [h, h'] using defect_geo f x x' z z' t) (defect_nonneg ..)

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

theorem D_pack (x x' : Raw B X) (y y' : Raw B Y) :
    D (pack x y) (pack x' y') = D x x' + D y y' :=
  defect_pack (fun _ => id) (fun _ => id) _ _ _ _

theorem D_shift (x x' : Raw B X) (s : ℝ) :
    D (shift x s) (shift x' s) = D x x' :=
  defect_shift ..

theorem D_geo (x x' z z' : Raw B X) (t : I) :
    D (geo x x' t) (geo z z' t) ≤
      (1 - algebraMap ℝ _ t) * D x z + algebraMap ℝ _ t * D x' z' :=
  defect_geo ..

variable {x x' : Raw B X} {y y' : Raw B Y} {l u : ℝ}

theorem Caps.pack (hx : Caps l u x) (hy : Caps l u y) : Caps l u (pack x y) :=
  (hx.and hy).mono fun _ h => h.1.pack h.2

theorem Bounded.pack (hx : x.Bounded) (hy : y.Bounded) : (pack x y).Bounded := by
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  exact ⟨_, _, hx.pack hy⟩

theorem Tie.pack (hx : x.Tie x') (hy : y.Tie y') : (pack x y).Tie (pack x' y') where
  le := by rw [D_pack, hx.le, hy.le, add_zero]
  ge := by rw [D_pack, hx.ge, hy.ge, add_zero]

theorem Live.pack (hx : x.Live) (hy : y.Live) : (pack x y).Live where
  bounded := hx.bounded.pack hy.bounded
  self_id := (hx.tie.pack hy.tie).le
  self_neg := (defect_pack (fun _ a => -a) (fun _ b => -b) x y x y).trans
    (by rw [hx.self_neg, hy.self_neg, add_zero])

theorem Caps.shift (hx : Caps l u x) (s : ℝ) : Caps (l+s) (u+s) (shift x s) :=
  hx.mono fun _ h => h.shift s

theorem Bounded.shift (hx : x.Bounded) (s : ℝ) : (shift x s).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.shift s⟩

theorem Tie.shift (hx : x.Tie x') (s : ℝ) : (shift x s).Tie (shift x' s) where
  le := by rw [D_shift, hx.le]
  ge := by rw [D_shift, hx.ge]

theorem Live.shift (hx : x.Live) (s : ℝ) : (shift x s).Live where
  bounded := hx.bounded.shift s
  self_id := (hx.tie.shift s).le
  self_neg := (defect_shift ..).trans hx.self_neg

theorem Caps.geo (hx : Caps l u x) (hx' : Caps l u x') (t : I) :
    Caps l u (geo x x' t) :=
  (hx.and hx').mono fun _ h => h.1.chord h.2 t

theorem Bounded.geo (hx : x.Bounded) (hx' : x'.Bounded) (t : I) :
    (geo x x' t).Bounded := by
  obtain ⟨_, _, hx, hx'⟩ := hx.pair hx'
  exact ⟨_, _, hx.geo hx' t⟩

theorem Tie.geo {z z' : Raw B X} (hx : x.Tie x') (hz : z.Tie z') (t : I) :
    (geo x z t).Tie (geo x' z' t) :=
  ⟨defect_geo_zero hx.le hz.le t, defect_geo_zero hx.ge hz.ge t⟩

theorem Live.geo (hx : x.Live) (hx' : x'.Live) (t : I) : (geo x x' t).Live where
  bounded := hx.bounded.geo hx'.bounded t
  self_id := (hx.tie.geo hx'.tie t).le
  self_neg := defect_geo_zero hx.self_neg hx'.self_neg t

end Raw

variable {ι : Type*} {B : Batch ι} {X Y : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

namespace Obj

/-- Product of states (parallel registers). -/
def pack (a : Obj B X) (b : Obj B Y) : Obj B (fun i => X i × Y i) :=
  (a.rep.pack b.rep).obj

/-- Central shift in temperature. -/
def shift (a : Obj B X) (s : ℝ) :=
  (a.rep.shift s).obj

/-- Geodesic fraction t. -/
def geo (a b : Obj B X) (t : I) :=
  (a.rep.geo b.rep t).obj

end Obj

namespace Raw

variable {x x' : Raw B X} {y : Raw B Y} {a a' : Obj B X} {b : Obj B Y}

theorem Shows.pack (hx : x.Shows a) (hy : y.Shows b) :
    (pack x y).Shows (a.pack b) :=
  (a.live_rep.pack b.live_rep).shows.congr (hx.live.pack hy.live)
    ((hx.tie a.shows).pack (hy.tie b.shows))

theorem Shows.shift (hx : x.Shows a) (s : ℝ) :
    (shift x s).Shows (a.shift s) :=
  (a.live_rep.shift s).shows.congr (hx.live.shift s) ((hx.tie a.shows).shift s)

theorem Shows.geo (hx : x.Shows a) (hx' : x'.Shows a') (t : I) :
    (geo x x' t).Shows (a.geo a' t) :=
  (a.live_rep.geo a'.live_rep t).shows.congr (hx.live.geo hx'.live t)
    ((hx.tie a.shows).geo (hx'.tie a'.shows) t)

end Raw

namespace Obj

theorem length_pack (a : Obj B X) (b : Obj B Y) :
    length (pack a b) = length a + length b := by
  rw [← (a.shows.pack b.shows).length_eq, Raw.length_pack, a.shows.length_eq, b.shows.length_eq]

theorem length_shift (a : Obj B X) (s : ℝ) :
    length (shift a s) = length a + algebraMap ℝ _ s * B.mass X := by
  rw [← (a.shows.shift s).length_eq, Raw.length_shift, a.shows.length_eq]

theorem length_geo (a b : Obj B X) (t : I) :
    length (geo a b t) = (1 - algebraMap ℝ _ t) * length a + algebraMap ℝ _ t * length b := by
  rw [← (a.shows.geo b.shows t).length_eq, Raw.length_geo, a.shows.length_eq, b.shows.length_eq]

theorem D_pack (a a' : Obj B X) (b b' : Obj B Y) :
    D (pack a b) (pack a' b') = D a a' + D b b' := by
  rw [← (a.shows.pack b.shows).D_eq (a'.shows.pack b'.shows), Raw.D_pack,
    a.shows.D_eq a'.shows, b.shows.D_eq b'.shows]

@[simp] theorem D_shift (a b : Obj B X) (s : ℝ) :
    D (shift a s) (shift b s) = D a b := by
  rw [← (a.shows.shift s).D_eq (b.shows.shift s), Raw.D_shift, a.shows.D_eq b.shows]

theorem D_geo (a a' b b' : Obj B X) (t : I) :
    D (geo a a' t) (geo b b' t) ≤
      (1 - algebraMap ℝ _ t) * D a b + algebraMap ℝ _ t * D a' b' := by
  rw [← (a.shows.geo a'.shows t).D_eq (b.shows.geo b'.shows t),
    ← a.shows.D_eq b.shows, ← a'.shows.D_eq b'.shows]
  exact Raw.D_geo ..

section Pack

variable (B X Y) in
theorem pack_anchor (t : ℝ) :
    pack (anchor B X t) (anchor B Y t) = anchor B (fun i => X i × Y i) t :=
  ((Raw.shows_anchor B X t).pack (Raw.shows_anchor B Y t)).unique
    (Raw.shows_anchor B _ t) (funext fun i => ((B.arena i).anchor_prod ..).symm)

variable {a a' : Obj B X} {b b' : Obj B Y}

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

@[simp] theorem shift_zero (a : Obj B X) : shift a 0 = a :=
  (a.shows.shift 0).unique a.shows (funext fun i => (B.arena i).shift_zero ..)

theorem shift_shift (a : Obj B X) (s t : ℝ) :
    shift (shift a s) t = shift a (s + t) :=
  ((a.shows.shift s).shift t).unique (a.shows.shift (s+t))
    (funext fun i => (B.arena i).shift_shift ..)

variable (B X) in
@[simp] theorem shift_anchor (s t : ℝ) :
    shift (anchor B X s) t = anchor B X (s+t) :=
  ((Raw.shows_anchor B X s).shift t).unique (Raw.shows_anchor B X (s+t))
    (funext fun i => (B.arena i).shift_anchor ..)

theorem shift_pack (a : Obj B X) (b : Obj B Y) (s : ℝ) :
    shift (pack a b) s = pack (shift a s) (shift b s) :=
  ((a.shows.pack b.shows).shift s).unique ((a.shows.shift s).pack (b.shows.shift s))
    (funext fun i => (B.arena i).shift_pack ..)

@[simp] theorem shift_neg_cancel (a : Obj B X) (s : ℝ) : shift (shift a s) (-s) = a := by
  rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] theorem shift_neg_cancel' (a : Obj B X) (s : ℝ) : shift (shift a (-s)) s = a := by
  rw [shift_shift, neg_add_cancel, shift_zero]

variable {a a' b b' : Obj B X} {s t : ℝ}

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

@[simp] theorem geo_self (a : Obj B X) (t : I) : geo a a t = a :=
  (a.shows.geo a.shows t).unique a.shows (funext fun _ => chord_same ..)

@[simp] theorem geo_zero (a b : Obj B X) : geo a b 0 = a :=
  (a.shows.geo b.shows 0).unique a.shows (funext fun _ => chord_zero ..)

@[simp] theorem geo_one (a b : Obj B X) : geo a b 1 = b :=
  (a.shows.geo b.shows 1).unique b.shows (funext fun _ => chord_one ..)

theorem geo_symm (a b : Obj B X) (t : I) :
    geo b a (unitInterval.symm t) = geo a b t :=
  (b.shows.geo a.shows _).unique (a.shows.geo b.shows t) (funext fun _ => chord_symm ..)

theorem geo_shift (a b : Obj B X) (u v : ℝ) (t : I) :
    geo (shift a u) (shift b v) t = shift (geo a b t) ((1 - t : ℝ) * u + t * v) :=
  ((a.shows.shift u).geo (b.shows.shift v) t).unique ((a.shows.geo b.shows t).shift _)
    (funext fun i => (B.arena i).chord_shift ..)

variable (B X) in
theorem geo_anchor (u v : ℝ) (t : I) :
    geo (anchor B X u) (anchor B X v) t = anchor B X ((1 - t : ℝ) * u + t * v) := by
  simpa using geo_shift (anchor B X 0) (anchor B X 0) u v t

theorem geo_pack (a a' : Obj B X) (b b' : Obj B Y) (t : I) :
    geo (pack a b) (pack a' b') t = pack (geo a a' t) (geo b b' t) :=
  ((a.shows.pack b.shows).geo (a'.shows.pack b'.shows) t).unique
    ((a.shows.geo a'.shows t).pack (b.shows.geo b'.shows t))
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
theorem le_shift (a : Obj B X) (h : 0 ≤ s) : a ≤ shift a s := by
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

theorem shift_mono_right (a : Obj B X) (h : s ≤ t) : shift a s ≤ shift a t := by
  rw [shift_le_iff, shift_shift]
  exact le_shift _ (sub_nonneg.mpr h)

theorem shift_mono (h : a ≤ b) (hs : s ≤ t) : shift a s ≤ shift b t :=
  (shift_mono_left h s).trans (shift_mono_right _ hs)

theorem shift_le (a : Obj B X) (h : s ≤ 0) : shift a s ≤ a := by
  simpa using shift_mono_right a h

end Obj
