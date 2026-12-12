module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Grade
public import Mathlib.Order.ModularLattice

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter
open scoped Alphabet unitInterval
variable {ι : Type*} {B : Batch ι} {X Y : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

namespace Obj

/-- Lower output of comparator (use meet notation). -/
def low (a b : Obj B X) : Obj B X := gradeQ (fun _ => diffChart _) (pack a b)

/-- Upper output of comparator (use join notation). -/
def high (a b : Obj B X) : Obj B X := gradeK (fun _ => diffChart _) (pack a b)

variable {a b c : Obj B X}

theorem le_low : c ≤ low a b ↔ c ≤ a ∧ c ≤ b := by
  unfold low
  rw [le_gradeQ Tile.diff]
  simp only [diffChart_apply, sub_eq_add_neg]
  exact (map_row_iff (f := fun _ => id) (g := fun _ p => -(id p))).trans
    (and_congr map_id_iff ((map_neg_iff (f := fun _ => id)).trans map_id_iff))

theorem high_le : high a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold high
  rw [gradeK_le Tile.diff]
  simp only [diffChart_symm_apply, zero_add]
  exact map_to_pack.trans (and_congr map_id_iff map_id_iff)

instance : Lattice (Obj B X) where
  inf := low
  sup := high
  inf_le_left a b := (le_low.mp (le_refl (low a b))).1
  inf_le_right a b := (le_low.mp (le_refl (low a b))).2
  le_inf _ _ _ h k := le_low.mpr ⟨h, k⟩
  le_sup_left a b := (high_le.mp (le_refl (high a b))).1
  le_sup_right a b := (high_le.mp (le_refl (high a b))).2
  sup_le _ _ _ h k := high_le.mpr ⟨h, k⟩

theorem gradeQ_diff (a b : Obj B X) :
    gradeQ (fun _ => diffChart _) (pack a b) = a ⊓ b := by rfl

theorem gradeK_diff (a b : Obj B X) :
    gradeK (fun _ => diffChart _) (pack a b) = a ⊔ b := by rfl

end Obj

namespace Raw

@[expose] def lowOut (x y : Raw B X) : Raw B X :=
  fun i => Arena.lowOut (x i) (y i)
@[expose] def highOut (x y : Raw B X) : Raw B X :=
  fun i => Arena.highOut (x i) (y i)

variable {x y : Raw B X} {a b : Obj B X}

theorem Shows.inf (hx : x.Shows a) (hy : y.Shows b) :
    (lowOut x y).Shows (a ⊓ b) :=
  (hx.pack hy).gradeQ Tile.diff

theorem Shows.sup (hx : x.Shows a) (hy : y.Shows b) :
    (highOut x y).Shows (a ⊔ b) :=
  (hx.pack hy).gradeK Tile.diff

omit [∀ i, Alphabet (X i)] in
theorem length_lowOut (x y : Raw B X) :
    length (lowOut x y) = length x - D x y := by
  simp only [length, D, defect, ← Scale.eval_sub]
  exact B.eval_congr (Eventually.of_forall fun _ => Arena.length_lowOut ..)

end Raw

namespace Obj

theorem length_inf (a b : Obj B X) : length (a ⊓ b) = length a - D a b := by
  rw [← (a.shows.inf b.shows).length_eq, Raw.length_lowOut,
    a.shows.length_eq, a.shows.D_eq b.shows]

theorem valuation (a b : Obj B X) :
    length (a ⊓ b) + length (a ⊔ b) = length a + length b :=
  (length_grade Tile.diff (pack a b)).trans (length_pack a b)

theorem length_sup (a b : Obj B X) : length (a ⊔ b) = length b + D a b := by
  linarith [valuation a b, length_inf a b]

theorem D_via_inf (a b : Obj B X) : D a b = length a - length (a ⊓ b) := by
  rw [length_inf, sub_sub_cancel]

theorem D_via_sup (a b : Obj B X) : D a b = length (a ⊔ b) - length b := by
  rw [length_sup, add_sub_cancel_left]

variable {a a' b c : Obj B X} {p p' : Obj B Y}

theorem D_inf_right_of_le (h : a ≤ c) (b : Obj B X) : D a (b ⊓ c) = D a b := by
  rw [D_via_inf, D_via_inf a b, ← inf_assoc,
    inf_eq_left.mpr (inf_le_left.trans h : a ⊓ b ≤ c)]

theorem D_sup_left_of_le (h : c ≤ b) (a : Obj B X) : D (a ⊔ c) b = D a b := by
  rw [D_via_sup, D_via_sup a b, sup_assoc, sup_eq_right.mpr h]

instance : IsModularLattice (Obj B X) where
  sup_inf_le_assoc_of_le {a} b {c} h := by
    have le : a ⊔ b ⊓ c ≤ (a ⊔ b) ⊓ c :=
      le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)
    apply Eq.ge
    apply eq_of_length_le le
    rw [length_sup, length_inf b c, D_inf_right_of_le h]
    -- LHS expansion
    have eq : length ((a ⊔ b) ⊓ c) = length b + D a b - D b c := by
      rw [length_inf, length_sup, sup_comm a b, D_sup_left_of_le h]
    rw [eq]
    linarith

theorem map_from_inf {f : ∀ i, X i → Y i} :
    Map f (a ⊓ a') p ↔ Map f a p ∧ Map f a' p := by
  constructor
  · intro h; exact ⟨h.mono_left inf_le_left, h.mono_left inf_le_right⟩
  · rintro ⟨h, h'⟩
    rw [← gradeQ_diff, map_gradeQ Tile.diff]
    exact (h.row h'.neg).of_near (by
      simpa [sub_eq_add_neg] using
        (h.quasi.map_sub (fun i (p : X i × X i) => p.1) (fun _ p => p.2)).symm)

theorem map_to_sup {f : ∀ i, X i → Y i} :
    Map f a (p ⊔ p') ↔ Map f a p ∧ Map f a p' := by
  rw [← gradeK_diff, map_gradeK Tile.diff]
  simp only [diffChart_symm_apply, zero_add]
  exact map_to_pack

theorem Map.inf {f : ∀ i, X i → Y i} (h : Map f a p) (h' : Map f a' p') :
    Map f (a ⊓ a') (p ⊓ p') :=
  map_from_inf.mpr ⟨h.anti_right inf_le_left, h'.anti_right inf_le_right⟩

theorem Map.sup {f : ∀ i, X i → Y i} (h : Map f a p) (h' : Map f a' p') :
    Map f (a ⊔ a') (p ⊔ p') :=
  map_to_sup.mpr ⟨h.mono_left le_sup_left, h'.mono_left le_sup_right⟩

theorem pack_inf (a a' : Obj B X) (b b' : Obj B Y) :
    pack (a ⊓ a') (b ⊓ b') = pack a b ⊓ pack a' b' := by
  refine eq_of_length_le (le_inf (pack_mono inf_le_left inf_le_left)
    (pack_mono inf_le_right inf_le_right)) ?_
  rw [length_inf, length_pack, D_pack, length_pack, length_inf, length_inf]
  linarith

theorem pack_sup (a a' : Obj B X) (b b' : Obj B Y) :
    pack (a ⊔ a') (b ⊔ b') = pack a b ⊔ pack a' b' := by
  symm
  refine eq_of_length_le (sup_le (pack_mono le_sup_left le_sup_left)
    (pack_mono le_sup_right le_sup_right)) ?_
  rw [length_pack, length_sup (pack a b), D_pack, length_pack, length_sup, length_sup]
  linarith

theorem shift_inf (a b : Obj B X) (s : ℝ) :
    shift (a ⊓ b) s = shift a s ⊓ shift b s := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_shift_iff, le_inf_iff, le_inf_iff, ← le_shift_iff, ← le_shift_iff]

theorem shift_sup (a b : Obj B X) (s : ℝ) :
    shift (a ⊔ b) s = shift a s ⊔ shift b s := by
  apply eq_of_forall_ge_iff
  intro z
  rw [shift_le_iff, sup_le_iff, sup_le_iff, ← shift_le_iff, ← shift_le_iff]

variable {l u : ℝ}

theorem Band.inf (ha : Band l u a) (hb : Band l u b) : Band l u (a ⊓ b) :=
  ⟨ha.ordered, le_inf ha.lower hb.lower, inf_le_left.trans ha.upper⟩

theorem Band.sup (ha : Band l u a) (hb : Band l u b) : Band l u (a ⊔ b) :=
  ⟨ha.ordered, ha.lower.trans le_sup_left, sup_le ha.upper hb.upper⟩

variable {Q K : ι → Type}
variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)]

variable {e : ∀ i, X i ≃ Q i × K i}

theorem gradeQ_inf (he : Tile e) (a b : Obj B X) :
    gradeQ e (a ⊓ b) = gradeQ e a ⊓ gradeQ e b := by
  apply eq_of_forall_le_iff
  intro q
  rw [le_gradeQ he, map_from_inf, le_inf_iff, le_gradeQ he, le_gradeQ he]

theorem gradeK_sup (he : Tile e) (a b : Obj B X) :
    gradeK e (a ⊔ b) = gradeK e a ⊔ gradeK e b := by
  apply eq_of_forall_ge_iff
  intro k
  rw [gradeK_le he, map_to_sup, sup_le_iff, gradeK_le he, gradeK_le he]

end Obj

namespace Obj

variable {l u l' u' : ℝ} {a b : Obj B X}

@[expose] def clip (l u : ℝ) (a : Obj B X) : Obj B X :=
  (a ⊔ anchor B X l) ⊓ anchor B X u

theorem clip_alt (h : l ≤ u) (a : Obj B X) :
    clip l u a = (a ⊓ anchor B X u) ⊔ anchor B X l := by
  rw [clip, sup_comm a, sup_inf_assoc_of_le a (anchor_mono h), sup_comm]

theorem band_clip (h : l ≤ u) (a : Obj B X) : Band l u (clip l u a) :=
  ⟨h, le_inf le_sup_right (anchor_mono h), inf_le_right⟩

theorem clip_mono (hl : l ≤ l') (hu : u ≤ u') (ha : a ≤ b) :
    clip l u a ≤ clip l' u' b :=
  inf_le_inf (sup_le_sup ha (anchor_mono hl)) (anchor_mono hu)

theorem Band.clip_self (ha : Band l u a) : clip l u a = a := by
  rw [clip, sup_eq_left.mpr ha.lower, inf_eq_left.mpr ha.upper]

theorem clip_sup_eq (hb : b ≤ anchor B X l) (a : Obj B X) (u : ℝ) :
    clip l u (a ⊔ b) = clip l u a := by
  rw [clip, clip, sup_assoc, sup_eq_right.mpr hb]

theorem clip_inf_eq (hl : l ≤ u) (hb : anchor B X u ≤ b) (a : Obj B X) :
    clip l u (a ⊓ b) = clip l u a := by
  rw [clip_alt hl, clip_alt hl, inf_assoc, inf_eq_right.mpr hb]

theorem clip_clip (hl : l ≤ l') (h : l' ≤ u') (hu : u' ≤ u) (a : Obj B X) :
    clip l' u' (clip l u a) = clip l' u' a := by
  rw [show clip l u a = (_ ⊔ _) ⊓ _ from rfl,
    clip_inf_eq h (anchor_mono hu), clip_sup_eq (anchor_mono hl)]

theorem shift_clip (a : Obj B X) (l u s : ℝ) :
    shift (clip l u a) s = clip (l+s) (u+s) (shift a s) := by
  simp [clip, shift_inf, shift_sup]

theorem clip_pack (a : Obj B X) (b : Obj B Y) (l u : ℝ) :
    clip l u (pack a b) = pack (clip l u a) (clip l u b) := by
  simp only [clip, pack_inf, pack_sup, pack_anchor]

theorem Map.clip {f : ∀ i, X i → Y i} {b : Obj B Y}
    (h : Map f a b) (l u : ℝ) : Map f (clip l u a) (clip l u b) :=
  (h.sup (map_anchor h.quasi l)).inf (map_anchor h.quasi u)

end Obj

namespace Raw

@[expose] def clip (l u : ℝ) (x : Raw B X) :=
  lowOut (highOut x (anchor B X l)) (anchor B X u)

variable {l u : ℝ} {x : Raw B X}

theorem Bounded.caps_clip (hx : x.Bounded) (h : l ≤ u) : Caps l u (clip l u x) := by
  obtain ⟨_, _, hx⟩ := hx
  unfold clip
  filter_upwards [hx] with i hi
  exact ((hi.highOut (Arena.caps_anchor _ (le_refl l) le_rfl)).lowOut
    (Arena.caps_anchor _ (le_refl u) le_rfl)).mono
      (le_min (le_max_right ..) h) (min_le_right ..)

theorem Shows.clip {a : Obj B X} (hx : x.Shows a) (l u : ℝ) :
    (clip l u x).Shows (Obj.clip l u a) :=
  (hx.sup (shows_anchor B X l)).inf (shows_anchor B X u)

end Raw

theorem Obj.Band.exists_rep {l u : ℝ} {a : Obj B X} (ha : Band l u a) :
    ∃ x : Raw B X, x.Shows a ∧ x.Caps l u := by
  have hx := a.shows.clip l u
  rw [ha.clip_self] at hx
  exact ⟨_, hx, a.live_rep.bounded.caps_clip ha.ordered⟩

/-- Also available with bounds everywhere. -/
theorem Obj.Band.exists_caps {l u : ℝ} {a : Obj B X} (ha : Band l u a) :
    ∃ x : Raw B X, x.Shows a ∧ ∀ i, Arena.Caps l u (x i) := by
  classical
  obtain ⟨x, hx, hc⟩ := ha.exists_rep
  refine ⟨fun i => if Arena.Caps l u (x i) then (x i) else (B.arena i).anchor (X i) l,
    hx.congr_eventually (hc.mono fun i h => (ite_eq_left h).symm), fun i => ?_⟩
  dsimp only
  split
  · assumption
  · exact Arena.caps_anchor _ le_rfl ha.ordered

namespace Obj

theorem D_comparator (a b c d : Obj B X) :
    D (a ⊓ b) (c ⊓ d) + D (a ⊔ b) (c ⊔ d) ≤ D a c + D b d := by
  rw [← D_pack a]
  exact D_grade Tile.diff (pack a b) (pack c d)

theorem D_inf (a b c d : Obj B X) :
    D (a ⊓ b) (c ⊓ d) ≤ D a c + D b d :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_comparator ..)

theorem D_inf_right (a b c : Obj B X) : D (a ⊓ c) (b ⊓ c) ≤ D a b := by
  simpa only [D_self, add_zero] using D_inf a c b c

theorem D_sup (a b c d : Obj B X) :
    D (a ⊔ b) (c ⊔ d) ≤ D a c + D b d :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_comparator ..)

theorem D_sup_right (a b c : Obj B X) : D (a ⊔ c) (b ⊔ c) ≤ D a b := by
  simpa only [D_self, add_zero] using D_sup a c b c

theorem D_clip (l u : ℝ) (a b : Obj B X) :
    D (clip l u a) (clip l u b) ≤ D a b :=
  (D_inf_right ..).trans (D_sup_right ..)

end Obj
