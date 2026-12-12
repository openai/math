module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DigitWindows
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base

/-!
# Taking digit windows of LimitStates objects

Arrows, crossing identity, functoriality, length and D.

Partly adapted from Schanuel.Register.Grading and the iterated period arguments.
See also DigitWindows.Window (LabelOperators case) and the LimitStates API.
Project credits and notices thereby apply here too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

namespace LimitStates.Obj

open DigitWindows Filter

variable {ι : Type*} [Digit] [Arena.Facts] {B : Batch ι}
  {I J : Type} [Finite I] [Finite J]
  {X Y Z W : ι → DigitBand I}

section

variable (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) {a : MDeck B X} {b : MDeck B Y}
include h

lemma le_lowBits : b ≤ lowBits Y a ↔ Map (fun i => down (X i) (Y i)) a b :=
  map_id_iff.symm.trans (map_lowBits h)

lemma highBits_le : highBits Y a ≤ b ↔ Map (fun i => up (Y i) (X i)) b a :=
  map_id_iff.symm.trans (map_highBits h)

lemma map_down (a : MDeck B X) : Map (fun i => down (X i) (Y i)) a (lowBits Y a) :=
  (le_lowBits h).mp le_rfl

lemma map_up (a : MDeck B X) : Map (fun i => up (Y i) (X i)) (highBits Y a) a :=
  (highBits_le h).mp le_rfl

variable {X' Y' : ι → DigitBand J}
  {a' : MDeck B X'}
  {f : ∀ i, Labels (X i) → Labels (X' i)}
  {g : ∀ i, Labels (Y i) → Labels (Y' i)}

lemma Map.lowBits (h' : ∀ᶠ i in B.U, (Y' i).Shorter (X' i))
    (m : Map f a a')
    (c : B.Near (fun i x => down (X' i) (Y' i) (f i x)) (fun i x => g i (down (X i) (Y i) x))) :
    Map g (lowBits Y a) (lowBits Y' a') :=
  (map_lowBits h).mpr (((map_down h' a').comp m).of_near c)

lemma Map.highBits (h' : ∀ᶠ i in B.U, (Y' i).Shorter (X' i))
    (m : Map f a a')
    (c : B.Near (fun i x => f i (up (Y i) (X i) x)) (fun i x => up (Y' i) (X' i) (g i x))) :
    Map g (highBits Y a) (highBits Y' a') :=
  (map_highBits h').mpr ((m.comp (map_up h a)).of_near c)

end

section

lemma lowBits_self (a : MDeck B X) : lowBits X a = a := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_lowBits (.of_forall fun _ => .of_le le_rfl)]
  simp only [down_self]
  exact map_id_iff

lemma highBits_self (a : MDeck B X) : highBits X a = a := by
  apply eq_of_forall_ge_iff
  intro b
  rw [highBits_le (.of_forall fun _ => .of_le le_rfl)]
  simp only [up_self]
  exact map_id_iff

lemma lowBits_lowBits (h : ∀ᶠ i in B.U, (Y i).Shorter (X i))
    (g : ∀ᶠ i in B.U, (Z i).Shorter (Y i)) (a : MDeck B X) :
    lowBits Z (lowBits Y a) = lowBits Z a := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_lowBits g, map_lowBits h, le_lowBits ((g.and h).mono fun _ i => i.1.trans i.2)]
  exact map_near (.of_eventually ((h.and g).mono fun _ i x =>
    DFunLike.congr_fun (i.1.down_down i.2) x))

lemma highBits_highBits (h : ∀ᶠ i in B.U, (Y i).Shorter (X i))
    (g : ∀ᶠ i in B.U, (Z i).Shorter (Y i)) (a : MDeck B X) :
    highBits Z (highBits Y a) = highBits Z a := by
  apply eq_of_forall_ge_iff
  intro b
  rw [highBits_le g, map_highBits h, highBits_le ((g.and h).mono fun _ i => i.1.trans i.2)]
  exact map_near (.of_eventually ((h.and g).mono fun _ i x =>
    DFunLike.congr_fun (i.1.up_up i.2) x))

end

lemma length_bits (p : ∀ᶠ i in B.U, (X i).Widths (Y i) (Z i)) (a : MDeck B X) :
    (lowBits Y a).length + (highBits Z a).length = a.length := by
  obtain ⟨_,e,q⟩ := exists_patch p
  rw [lowBits_patch e q, highBits_patch e q, length_grade (fun i => (q i).good), length_retag e]

lemma D_bits (p : ∀ᶠ i in B.U, (X i).Widths (Y i) (Z i)) (a b : MDeck B X) :
    (lowBits Y a).D (lowBits Y b) + (highBits Z a).D (highBits Z b) ≤ a.D b := by
  obtain ⟨_,e,q⟩ := exists_patch p
  simp only [lowBits_patch e q, highBits_patch e q]
  exact (D_grade (fun i => (q i).good) ..).trans_eq (D_retag e a b)

/-! ### Crossing digits -/

/-- The two possible routings agree, by arrow and total length.
For length, adapt `OAI.LinearAlgebra.Matrix.Quench`'s interchange. -/
lemma bits_switch (h : ∀ᶠ i in B.U, (X i).Quad (Y i) (Z i) (W i)) (a : MDeck B X) :
    highBits Z (lowBits Y a) = lowBits Z (highBits W a) := by
  have xy := h.mono fun _ hi => hi.xy
  have zy := h.mono fun _ hi => hi.zy
  have wx := h.mono fun _ hi => hi.wx
  have wz := h.mono fun _ hi => hi.wz
  apply eq_of_length_le
  · rw [highBits_le zy, map_lowBits wz]
    exact ((map_down xy a).comp (map_up wx a)).congr_eventually (h.mono fun _ hi => hi.comm)
  · have s := h.mono fun _ hi => hi.zy.widths_hi
    have t := h.mono fun _ hi => hi.wz_widths
    have x := length_bits s (lowBits Y a)
    have y := length_bits t (highBits W a)
    rw [lowBits_lowBits xy (s.mono fun _ hi => hi.lo)] at x
    rw [highBits_highBits wx (t.mono fun _ hi => hi.hi)] at y
    apply le_of_eq
    linear_combination y - x + length_bits (h.mono fun _ hi => hi.wx_widths) a -
      length_bits (h.mono fun _ hi => hi.xy.widths_lo) a

-- This part is shared, mutatis mutandis, with DigitWindows.Window.

lemma window_high_low (h : ∀ᶠ i in B.U, Y i ≤ X i) (a : MDeck B X) :
    window Y a = highBits Y (lowBits (fun i => (X i).low (Y i).hi) a) :=
  (bits_switch (h.mono fun _ hi => DigitBand.quad_window hi) a).symm

lemma window_lo (h : ∀ᶠ i in B.U, Y i ≤ X i ∧ (Y i).lo = (X i).lo) (a : MDeck B X) :
    window Y a = lowBits Y a :=
  ((bits_switch (h.mono fun _ hi => DigitBand.quad_lo hi.1 hi.2) a).symm).trans
    (highBits_self _)

lemma window_hi (h : ∀ᶠ i in B.U, Y i ≤ X i ∧ (Y i).hi = (X i).hi) (a : MDeck B X) :
    window Y a = highBits Y a :=
  ((bits_switch (h.mono fun _ hi => DigitBand.quad_hi hi.1 hi.2) a).symm).trans
    (congrArg _ (lowBits_self _))

lemma window_self (a : MDeck B X) : window X a = a :=
  (window_lo (.of_forall fun _ => ⟨le_rfl,rfl⟩) a).trans (lowBits_self a)

lemma window_low (c : ι → I → ℤ) (a : MDeck B X) :
    window (fun i => (X i).low (c i)) a = lowBits _ a :=
  window_lo (.of_forall fun _ => ⟨DigitBand.low_le _ _,rfl⟩) a

lemma window_high (c : ι → I → ℤ) (a : MDeck B X) :
    window (fun i => (X i).high (c i)) a = highBits _ a :=
  window_hi (.of_forall fun _ => ⟨DigitBand.high_le _ _,rfl⟩) a

lemma window_window (h : ∀ᶠ i in B.U, Y i ≤ X i) (g : ∀ᶠ i in B.U, Z i ≤ Y i)
    (a : MDeck B X) : window Z (window Y a) = window Z a := by
  have q := (h.and g).mono fun i hg => DigitBand.quad_nested hg.1 hg.2
  rw [window, window, bits_switch q,
    lowBits_lowBits (q.mono fun _ hi => hi.wz) (g.mono fun _ hi => (DigitBand.finish hi).widths.lo),
    highBits_highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _)) (q.mono fun _ hi => hi.wx)]
  rfl

lemma length_cut (c : ι → I → ℤ) (a : MDeck B X) :
    length (window (fun i => (X i).low (c i)) a) +
    length (window (fun i => (X i).high (c i)) a) = length a := by
  rw [window_low, window_high]
  exact length_bits (.of_forall fun _ => (DigitBand.cut _ _).widths) a

lemma length_window (h : ∀ᶠ i in B.U, Y i ≤ X i) (a : MDeck B X) :
    length (window Y a) =
      length (window (fun i => (X i).low (Y i).hi) a) -
        length (window (fun i => (X i).low (Y i).lo) a) := by
  let lo := fun i => (Y i).lo
  let hi := fun i => (Y i).hi
  have t := length_bits (h.mono fun i g => (DigitBand.finish g).widths)
    (highBits (fun i => (X i).high (Y i).lo) a)
  rw [highBits_highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _))
    (h.mono fun i g => (DigitBand.finish g).widths.hi), ← window, ← window_high, ← window_high] at t
  linear_combination t + length_cut lo a - length_cut hi a

/-! ### Monotonicity etc. -/

section
variable (h : ∀ᶠ i in B.U, (Y i).Shorter (X i))
include h

lemma D_lowBits (a b : MDeck B X) :
    (lowBits Y a).D (lowBits Y b) ≤ a.D b :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_bits (h.mono fun _ hi => hi.widths_lo) a b)

lemma lowBits_mono : Monotone (lowBits Y : MDeck B X → _) :=
  fun _ _ h' => le_def.mpr (le_antisymm ((D_lowBits h ..).trans_eq (le_def.mp h')) (D_nonneg ..))

lemma lowBits_anchor (s : ℝ) :
    lowBits Y (anchor B _ s : MDeck B X) = anchor B _ s := by
  obtain ⟨_,e,p⟩ := exists_patch (h.mono fun _ hi => hi.widths_lo)
  rw [lowBits_patch e p, retag_anchor e, gradeQ_anchor B (fun i => (p i).good)]

lemma lowBits_shift (a : MDeck B X) (s : ℝ) :
    lowBits Y (a.shift s) = (lowBits Y a).shift s := by
  obtain ⟨_,e,p⟩ := exists_patch (h.mono fun _ hi => hi.widths_lo)
  simp only [lowBits_patch e p, retag_shift e, gradeQ_shift (fun i => (p i).good)]

lemma D_highBits (a b : MDeck B X) :
    (highBits Y a).D (highBits Y b) ≤ a.D b :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_bits (h.mono fun _ hi => hi.widths_hi) a b)

lemma highBits_mono : Monotone (highBits Y : MDeck B X → _) :=
  fun _ _ h' => le_def.mpr (le_antisymm ((D_highBits h ..).trans_eq (le_def.mp h')) (D_nonneg ..))

lemma highBits_anchor (s : ℝ) :
    highBits Y (anchor B _ s : MDeck B X) = anchor B _ s := by
  obtain ⟨_,e,p⟩ := exists_patch (h.mono fun _ hi => hi.widths_hi)
  rw [highBits_patch e p, retag_anchor e, gradeK_anchor B (fun i => (p i).good)]

lemma highBits_shift (a : MDeck B X) (s : ℝ) :
    highBits Y (a.shift s) = (highBits Y a).shift s := by
  obtain ⟨_,e,p⟩ := exists_patch (h.mono fun _ hi => hi.widths_hi)
  simp only [highBits_patch e p, retag_shift e, gradeK_shift (fun i => (p i).good)]

lemma Band.lowBits {l u : ℝ} {a : MDeck B X} (ha : Band l u a) :
    (lowBits Y a).Band l u :=
  ⟨ha.ordered, by rw [← lowBits_anchor h]; exact lowBits_mono h ha.lower,
    by rw [← lowBits_anchor h]; exact lowBits_mono h ha.upper⟩

lemma Band.highBits {l u : ℝ} {a : MDeck B X} (ha : Band l u a) :
    (highBits Y a).Band l u :=
  ⟨ha.ordered, by rw [← highBits_anchor h]; exact highBits_mono h ha.lower,
    by rw [← highBits_anchor h]; exact highBits_mono h ha.upper⟩

end

section

variable (h : ∀ᶠ i in B.U, Y i ≤ X i)
include h

lemma D_window (a b : MDeck B X) : (window Y a).D (window Y b) ≤ a.D b :=
  (D_lowBits (h.mono fun _ hi => (DigitBand.finish hi).widths.lo) ..).trans
    (D_highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _)) a b)

lemma window_mono : Monotone (window Y : MDeck B X → _) :=
  (lowBits_mono (h.mono fun _ hi => (DigitBand.finish hi).widths.lo)).comp
    (highBits_mono (.of_forall fun _ => .of_le (DigitBand.high_le _ _)))

lemma window_anchor (s : ℝ) :
    window Y (anchor B _ s : MDeck B X) = anchor B _ s := by
  rw [window, highBits_anchor (.of_forall fun _ => .of_le (DigitBand.high_le _ _)),
    lowBits_anchor (h.mono fun _ hi => (DigitBand.finish hi).widths.lo)]

lemma window_shift (a : MDeck B X) (s : ℝ) :
    window Y (a.shift s) = (window Y a).shift s := by
  rw [window, highBits_shift (.of_forall fun _ => .of_le (DigitBand.high_le _ _)),
    lowBits_shift (h.mono fun _ hi => (DigitBand.finish hi).widths.lo)]
  rfl

lemma Band.window {l u : ℝ} {a : MDeck B X} (ha : Band l u a) : (window Y a).Band l u :=
  (ha.highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _))).lowBits
    (h.mono fun _ hi => (DigitBand.finish hi).widths.lo)

end

/-! ### Cutting matrix arrows -/

variable {K L : ι → Region} (h : ∀ᶠ i in B.U, L i ≤ K i)
  {a : Obj B (fun i => Columns I (K i))}
  {b : Obj B (fun i => Columns J (K i))}
include h

lemma Map.pane_opP {M : ι → Matrix J I (PadicInt Digit.val)}
    (m : Map (fun i => opP (K i) (M i)) a b) :
    Map (fun i => opP (L i) (M i)) (pane L a) (pane L b) := by
  refine (m.highBits (g := fun i => opP ((K i).high (L i).lo) (M i))
    (.of_forall fun _ => .of_le (DigitBand.high_le _ _))
    (.of_forall fun _ => .of_le (DigitBand.high_le _ _))
    (.of_forall fun _ _ => (rise_opP ..).symm)).lowBits ?_ ?_ (.of_forall fun _ => fall_opP _ _ _)
  · exact h.mono fun _ hi => (DigitBand.finish (fun _ => hi)).widths.lo
  · exact h.mono fun _ hi => (DigitBand.finish (fun _ => hi)).widths.lo

lemma Map.pane_opZ {M : ι → Matrix J I ℤ}
    (m : Map (fun i => opZ (K i) (M i)) a b) :
    Map (fun i => opZ (L i) (M i)) (pane L a) (pane L b) := by
  simp only [← opP_int] at *
  exact m.pane_opP h

end LimitStates.Obj

namespace LimitStates.Raw.Shows

open Filter

variable {ι : Type*} [Digit] [Arena.Facts] {B : Batch ι} {I : Type} [Finite I]
  {X Y : ι → DigitBand I} {x : MDeckRaw B X} {y : MDeckRaw B Y} {a : MDeck B X}

lemma window (hx : x.Shows a)
    (h : ∀ᶠ i in B.U, ∃ p : Y i ≤ X i, y i = DigitBand.crop p (x i)) :
    y.Shows (a.window Y) := by
  rw [Obj.window, Obj.highBits_grade (fun i => (X i).cut (Y i).lo)]
  refine (hx.gradeK (fun i => ((X i).cut (Y i).lo).good)).lowBits
    (H := fun i => (X i).high (Y i).hi) ?_
  filter_upwards [h] with i hi
  obtain ⟨p,hp⟩ := hi
  exact ⟨(DigitBand.finish p).widths, hp⟩

end LimitStates.Raw.Shows

end OAI.NumberTheory.Transcendence.PeriodBounds
