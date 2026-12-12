module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates

/-!
# DigitBand gates

Two maps for digit cutting: down (common low digits) and up (common high digits).
Support arbitrary prime base, variable widths, independent widths on each wire.
Width-only identities and the square switching cuts in a nested digit window.

Includes code adapted from Schanuel.Register.Grading, Schanuel.ScalarTest.Permutation
and Schanuel.MomentPacking.Matching. See also the earlier work on words.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

namespace DigitWindows
variable [Digit]

/-- Reduction, totalized by zero if the target is longer. -/
def wordDown (J K : Region) : Word J →+ Word K :=
  if h : K.len ≤ J.len then (DigitRing.low h).toAddMonoidHom else 0

/-- Embedding as high digits, totalized by zero if the source is longer. -/
def wordUp (J K : Region) : Word J →+ Word K :=
  if h : J.len ≤ K.len then DigitRing.high h else 0

variable {I : Type}

def down (J K : DigitBand I) : Labels J →+ Labels K :=
  AddMonoidHom.pi fun i =>
    (wordDown (J i) (K i)).comp (Pi.evalAddMonoidHom _ i)

def up (J K : DigitBand I) : Labels J →+ Labels K :=
  AddMonoidHom.pi fun i =>
    (wordUp (J i) (K i)).comp (Pi.evalAddMonoidHom _ i)

abbrev fall (I : Type) (J K : Region) : Columns I J →+ Columns I K :=
  down (fun _ => J) (fun _ => K)

abbrev rise (I : Type) (J K : Region) : Columns I J →+ Columns I K :=
  up (fun _ => J) (fun _ => K)

variable {J K : Region}

lemma wordDown_eq (h : K.len ≤ J.len) :
    wordDown J K = (DigitRing.low h).toAddMonoidHom :=
  dite_eq_left h

lemma wordUp_eq (h : J.len ≤ K.len) :
    wordUp J K = DigitRing.high h :=
  dite_eq_left h

lemma down_apply (J K : DigitBand I) (x i) :
    down J K x i = wordDown (J i) (K i) (x i) := rfl

lemma up_apply (J K : DigitBand I) (x i) :
    up J K x i = wordUp (J i) (K i) (x i) := rfl

lemma down_self (X : DigitBand I) : down X X = .id _ :=
  AddMonoidHom.ext fun x => funext fun i => by
    rw [down_apply, wordDown_eq le_rfl]
    exact DigitRing.low_self _

lemma up_self (X : DigitBand I) : up X X = .id _ :=
  AddMonoidHom.ext fun x => funext fun i => by
    rw [up_apply, wordUp_eq le_rfl]
    exact DigitRing.high_self _

end DigitWindows

open DigitWindows Function

variable {I : Type}

namespace DigitBand

/-- DigitBand no wider (on each wire). -/
def Shorter (Y X : DigitBand I) : Prop := ∀ i, (Y i).len ≤ (X i).len

/-- Concatenation of widths, ignoring positions. -/
def Widths (X L H : DigitBand I) : Prop := ∀ i, (X i).len = (L i).len + (H i).len

def gap (X Y : DigitBand I) : DigitBand I :=
  fun i => ⟨0, ((X i).len - (Y i).len : ℕ), Int.natCast_nonneg _⟩

variable {X Y Z L H : DigitBand I}

lemma Shorter.of_le (h : Y ≤ X) : Y.Shorter X := fun i => Region.len_mono (h i)

lemma Shorter.trans (h : Z.Shorter Y) (g : Y.Shorter X) : Z.Shorter X :=
  fun i => le_trans (h i) (g i)

lemma Parts.widths (h : X.Parts L H) : X.Widths L H := fun i => (h i).1

lemma Widths.lo (h : X.Widths L H) : L.Shorter X := by
  intro i
  rw [h i]
  exact Nat.le_add_right ..

lemma Widths.hi (h : X.Widths L H) : H.Shorter X := by
  intro i
  rw [h i]
  exact Nat.le_add_left ..

lemma gap_len (X Y : DigitBand I) (i) : (X.gap Y i).len = (X i).len - (Y i).len := by
  simp only [gap, Region.len, sub_zero, Int.toNat_natCast]

lemma Shorter.widths_lo (h : Y.Shorter X) : X.Widths Y (X.gap Y) :=
  fun i => by rw [gap_len, Nat.add_sub_of_le (h i)]

lemma Shorter.widths_hi (h : Y.Shorter X) : X.Widths (X.gap Y) Y :=
  fun i => by rw [gap_len, Nat.sub_add_cancel (h i)]

variable [Digit]

lemma Shorter.down_down (h : Y.Shorter X) (g : Z.Shorter Y) :
    (down Y Z).comp (down X Y) = down X Z :=
  AddMonoidHom.ext fun x => funext fun i => by
    rw [AddMonoidHom.comp_apply, down_apply, down_apply, down_apply,
      wordDown_eq (h i), wordDown_eq (g i), wordDown_eq ((g.trans h) i)]
    exact DigitRing.low_comp (h i) (g i) _

lemma Shorter.up_up (h : Y.Shorter X) (g : Z.Shorter Y) :
    (up Y X).comp (up Z Y) = up Z X :=
  AddMonoidHom.ext fun x => funext fun i => by
    rw [AddMonoidHom.comp_apply, up_apply, up_apply, up_apply,
      wordUp_eq (h i), wordUp_eq (g i), wordUp_eq ((g.trans h) i)]
    exact DigitRing.high_comp (h i) (g i) _

/-- As for `DigitBand.Parts.split`, ignoring positions. -/
def Widths.split (h : X.Widths L H) : Labels X ≃ Labels L × Labels H :=
  OAI.NumberTheory.Transcendence.Schanuel.piChart fun i => DigitRing.chart _ _ (h i)

lemma Widths.good (h : X.Widths L H) : GoodChart h.split :=
  OAI.NumberTheory.Transcendence.Schanuel.good_piChart _ fun i => DigitRing.goodChart _ _ (h i)

lemma Widths.proj (h : X.Widths L H) : h.good.proj = down X L :=
  AddMonoidHom.ext fun x => funext fun i => by
    rw [down_apply, wordDown_eq (h.lo i)]
    rfl

lemma Widths.incl (h : X.Widths L H) : h.good.incl = up H X :=
  AddMonoidHom.ext fun x => funext fun i => by
    rw [up_apply, wordUp_eq (h.hi i)]
    change (DigitRing.goodChart _ _ (h i)).incl (x i) = _
    rw [DigitRing.good_incl]

lemma Widths.exact (h : X.Widths L H) : Exact (up H X) (down X L) := by
  rw [← h.incl, ← h.proj]; exact h.good.exact

lemma Parts.proj (p : X.Parts L H) : p.good.proj = down X L := p.widths.proj

lemma Parts.incl (p : X.Parts L H) : p.good.incl = up H X := p.widths.incl

lemma Shorter.surj (h : Y.Shorter X) : Surjective (down X Y) := by
  rw [← h.widths_lo.proj]
  exact h.widths_lo.good.surjective

lemma Shorter.inj (h : Y.Shorter X) : Injective (up Y X) := by
  rw [← h.widths_hi.incl]
  exact h.widths_hi.good.injective

end DigitBand

namespace DigitBand

/-- Width parallelogram for crossing cuts: X → Y ← Z and X ← W → Z.
All columns reduce X → Y, W → Z and high-embed Z → Y, W → X. -/
structure Quad (X Y Z W : DigitBand I) : Prop where
  xy : Y.Shorter X
  zy : Z.Shorter Y
  sum : ∀ i, (X i).len + (Z i).len = (W i).len + (Y i).len

namespace Quad
variable {X Y Z W : DigitBand I} (h : Quad X Y Z W)
include h

lemma wx_widths : X.Widths (Y.gap Z) W := by
  intro i
  rw [gap_len]
  have := h.sum i
  have := h.zy i
  omega

lemma wz_widths : W.Widths Z (X.gap Y) := by
  intro i
  rw [gap_len]
  have := h.sum i
  have := h.xy i
  omega

lemma wx : W.Shorter X := h.wx_widths.hi
lemma wz : Z.Shorter W := h.wz_widths.lo

variable [Digit]

-- Adapting Schanuel.ScalarTest.Permutation to any prime base.
lemma comm (w : Labels W) :
    down X Y (up W X w) = up Z Y (down W Z w) := by
  funext i
  rw [down_apply, up_apply, up_apply, down_apply,
    wordDown_eq (h.xy i), wordDown_eq (h.wz i),
    wordUp_eq (h.wx i), wordUp_eq (h.zy i)]
  change DigitRing.low (h.xy i) (DigitRing.high (h.wx i) (w i)) =
    DigitRing.high (h.zy i) (DigitRing.low (h.wz i) (w i))
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (w i)
  rw [← hz, DigitRing.high_intCast, map_mul, map_pow, map_natCast, map_intCast,
    map_intCast, DigitRing.high_intCast, show (X i).len - (W i).len = (Y i).len - (Z i).len by
      have := h.sum i; omega]

lemma exact : Exact ((up W X).prod (down W Z)) ((down X Y).coprod (- up Z Y)) := by
  rintro ⟨x,z⟩
  change down X Y x + -(up Z Y z) = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro hx
    obtain ⟨w,rfl⟩ := (h.wx_widths.exact x).mp (by
      rw [← h.xy.down_down h.zy.widths_hi.lo, AddMonoidHom.comp_apply, hx]
      exact h.zy.widths_hi.exact.apply_apply_eq_zero z)
    rw [h.comm] at hx
    exact ⟨w, Prod.ext rfl (h.zy.inj hx)⟩
  · rintro ⟨w,hw⟩
    rw [← show up W X w = x from congrArg Prod.fst hw,
      ← show down W Z w = z from congrArg Prod.snd hw]
    exact h.comm w

end Quad
end DigitBand

namespace DigitBand

variable {X Y Z : DigitBand I}

/-- Crossing cuts at Y. -/
lemma quad_window (h : Y ≤ X) :
    Quad X (X.low Y.hi) Y (X.high Y.lo) := by
  refine ⟨.of_le (X.low_le _), .of_le ?_, ?_⟩
  · intro i
    obtain ⟨a,b⟩ := h i
    exact ⟨a, by simp [hi, b]⟩
  · intro i
    obtain ⟨a,b⟩ := h i
    have := (Y i).le
    simp only [Region.len, low_apply, high_apply, Region.high_lo, Region.high_hi, Region.low_lo,
      Region.low_hi, lo, hi]
    omega

lemma quad_lo (h : Y ≤ X) (g : Y.lo = X.lo) :
    Quad X Y Y (X.high Y.lo) := by
  have hl : X.low Y.hi = Y := by
    funext i
    have lo : (Y i).lo = (X i).lo := congrFun g i
    exact Region.ext lo.symm (by simp [hi, ← lo, (h i).2, (Y i).le])
  simpa only [hl] using quad_window h

lemma quad_hi (h : Y ≤ X) (g : Y.hi = X.hi) :
    Quad X X Y (X.high Y.lo) := by
  have hl : X.low Y.hi = X := funext fun i => Region.low_of_ge _ (congrFun g i).ge
  simpa only [hl] using quad_window h

/-- Crossing cuts for nested windows. -/
lemma quad_nested (h : Y ≤ X) (g : Z ≤ Y) :
    Quad (X.high Y.lo) Y (Y.high Z.lo) (X.high Z.lo) := by
  refine ⟨(finish h).widths.lo, .of_le (Y.high_le _), ?_⟩
  intro i
  obtain ⟨a,b⟩ := h i
  obtain ⟨c,d⟩ := g i
  have := (Z i).le
  simp only [Region.len, high_apply, Region.high_lo, Region.high_hi, lo]
  omega

end DigitBand

namespace DigitWindows

/-! ### Matrix maps -/

variable [Digit] {J K : Region} {H : Type}

-- Adapted from Schanuel.MomentPacking.Matching: `line_smul`, `line_pAct`.
lemma map_word_p (f : Word J →+ Word K) (z : PadicInt Digit.val) (x : Word J) :
    f (PadicInt.toZModPow J.len z * x) = PadicInt.toZModPow K.len z * f x := by
  let u := (PadicInt.toZModPow (max J.len K.len) z).val
  have h (t : ℕ) (ht : t ≤ max J.len K.len) :
      PadicInt.toZModPow t z = (u : DigitRing t) := by
    rw [← PadicInt.cast_toZModPow _ _ ht]
    exact ZMod.cast_eq_val _
  rw [h _ (le_max_left ..), h _ (le_max_right ..), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

variable [Finite I]

lemma map_opP (f : Word J →+ Word K) (M : Matrix H I (PadicInt Digit.val)) (x) :
    f ∘ opP J M x = opP K M (f ∘ x) := by
  cases nonempty_fintype I
  funext i
  simp [opP_eq, op_apply, Matrix.mulVec, dotProduct, dropP, map_word_p]

lemma map_opZ (f : Word J →+ Word K) (M : Matrix H I ℤ) (x) :
    f ∘ opZ J M x = opZ K M (f ∘ x) := by
  cases nonempty_fintype I
  rw [opZ_apply, opZ_apply]
  exact mv_intCast_map ..

variable (J K)

lemma fall_opZ (M : Matrix H I ℤ) (x) :
    fall H J K (opZ J M x) = opZ K M (fall I J K x) :=
  map_opZ (wordDown J K) M x

lemma rise_opZ (M : Matrix H I ℤ) (x) :
    rise H J K (opZ J M x) = opZ K M (rise I J K x) :=
  map_opZ (wordUp J K) M x

lemma fall_opP (M : Matrix H I (PadicInt Digit.val)) (x) :
    fall H J K (opP J M x) = opP K M (fall I J K x) :=
  map_opP (wordDown J K) M x

lemma rise_opP (M : Matrix H I (PadicInt Digit.val)) (x) :
    rise H J K (opP J M x) = opP K M (rise I J K x) :=
  map_opP (wordUp J K) M x

end DigitWindows

end OAI.NumberTheory.Transcendence.PeriodBounds
