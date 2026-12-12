module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RibbonGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Exactness

/-!
# LabelOperators: taking digit windows

Totalized operations lowBits, highBits (meaningful when output
is eventually no longer on each wire); then window (meaningful
for an eventual sub-ribbon). Gates only have to behave eventually;
the crossing identity comes right out of LabelOperators exactness.

Builds on Schanuel.Register.Grading.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Scale
open Filter OAI.NumberTheory.Transcendence.PeriodBounds

variable {ι I : Type} [Finite I] [Digit] (S : Scale ι)

/-- Narrow width on a register. -/
abbrev Brief (J : ι → Region) := S.Narrow (fun i => Word (J i))

/-- Narrow width on a ribbon of registers. -/
abbrev Slender (X : ι → DigitBand I) := S.Narrow (fun i => Labels (X i))

lemma brief_of_len {J K : ι → Region} [S.Brief K]
    (h : ∀ᶠ i in S.U, (J i).len ≤ (K i).len) : S.Brief J := by
  apply S.narrow_of_dvd (X := fun i => Word (K i))
  filter_upwards [h] with i hi
  rw [Word, Word, DigitRing, DigitRing, Nat.card_zmod, Nat.card_zmod]
  exact pow_dvd_pow _ hi

lemma brief_of_le {J K : ι → Region} [S.Brief K]
    (h : ∀ᶠ i in S.U, J i ≤ K i) : S.Brief J :=
  S.brief_of_len (h.mono fun _ hi => Region.len_mono hi)

lemma slender_of_shorter {X Y : ι → DigitBand I} [S.Slender X]
    (h : ∀ᶠ i in S.U, (Y i).Shorter (X i)) : S.Slender Y := by
  apply S.narrow_of_dvd (X := fun i => Labels (X i))
  filter_upwards [h] with i hi
  exact AddSubgroup.card_dvd_of_injective _ hi.inj

lemma slender_of_le {X Y : ι → DigitBand I} [S.Slender X]
    (h : ∀ᶠ i in S.U, Y i ≤ X i) : S.Slender Y :=
  S.slender_of_shorter (h.mono fun _ hi => .of_le hi)

instance (z : ι → ℤ) : S.Brief (fun i => Region.point (z i)) := by
  exact ⟨0, Eventually.of_forall fun i => by simp [Word, DigitRing.width_eq]⟩

variable (J : ι → Region) [S.Brief J] (z : ι → ℤ)

instance : S.Brief (fun i => (J i).low (z i)) :=
  S.brief_of_le (.of_forall fun _ => Region.low_le ..)
instance : S.Brief (fun i => (J i).high (z i)) :=
  S.brief_of_le (.of_forall fun _ => Region.high_le ..)
instance : S.Brief (fun i => (J i).shift (z i)) :=
  S.brief_of_len (.of_forall fun _ => (Region.len_shift ..).le)

instance : S.Slender (fun i => (J i).all I) :=
  inferInstanceAs (S.Narrow (fun i => I → Word (J i)))

variable (X : ι → DigitBand I) [S.Slender X] (c : ι → I → ℤ)

instance : S.Slender (fun i => (X i).low (c i)) :=
  S.slender_of_le (.of_forall fun _ => DigitBand.low_le _ _)
instance : S.Slender (fun i => (X i).high (c i)) :=
  S.slender_of_le (.of_forall fun _ => DigitBand.high_le _ _)
instance : S.Slender (fun i => (X i).shift (c i)) :=
  S.narrow_of_equiv fun i => ((X i).slide (c i)).toEquiv

end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.PeriodBounds

namespace LimitStates.Scale
export OAI.Analysis.Scale (Brief Slender)
end LimitStates.Scale

namespace LabelOperators

open DigitWindows LimitStates Filter

variable {ι I : Type} [Digit] {S : Scale ι} (C : LabelOperators S) [Finite I]
variable {X : ι → DigitBand I} [S.Slender X]

abbrev Deck (X : ι → DigitBand I) [S.Slender X] := C.Obj (fun i => Labels (X i))

/-- Quotient at down (retain low-order digits). -/
def lowBits (Y : ι → DigitBand I) [S.Slender Y] (a : C.Deck X) : C.Deck Y :=
  C.forward (fun i => down (X i) (Y i)) a

/-- Kernel grade at up (retain high-order digits). -/
def highBits (Y : ι → DigitBand I) [S.Slender Y] (a : C.Deck X) : C.Deck Y :=
  C.back (fun i => up (Y i) (X i)) a

/-- Residue at `Y`: grade kernel at left cut, then quotient at right cut.
Assumes eventually `Y i ≤ X i`; meaning on other inputs is conventional. -/
def window (Y : ι → DigitBand I) [S.Slender Y] (a : C.Deck X) : C.Deck Y :=
  C.lowBits Y (C.highBits (fun i => (X i).high (Y i).lo) a)

abbrev pane {J : ι → Region} [S.Brief J] (K : ι → Region) [S.Brief K]
    (a : C.Obj (fun i => Columns I (J i))) : C.Obj (fun i => Columns I (K i)) :=
  C.window (X := fun i _ => J i) (fun i _ => K i) a

variable {Y Z W : ι → DigitBand I} [S.Slender Y] [S.Slender Z] [S.Slender W]

lemma size_bits (h : ∀ᶠ i in S.U, (X i).Widths (Y i) (Z i)) (a : C.Deck X) :
    C.size (C.lowBits Y a) + C.size (C.highBits Z a) = C.size a :=
  C.size_right_exact (h.mono fun _ hi => hi.lo.surj) (h.mono fun _ hi => hi.exact) a

lemma lowBits_self (a : C.Deck X) : C.lowBits X a = a := by
  simp only [lowBits, down_self, forward_id]

lemma highBits_self (a : C.Deck X) : C.highBits X a = a := by
  simp only [highBits, up_self, back_id]

lemma lowBits_lowBits (h : ∀ᶠ i in S.U, (Y i).Shorter (X i))
    (g : ∀ᶠ i in S.U, (Z i).Shorter (Y i)) (a : C.Deck X) :
    C.lowBits Z (C.lowBits Y a) = C.lowBits Z a := by
  unfold lowBits
  rw [← C.forward_comp]; exact C.forward_congr ((h.and g).mono fun _ hg => hg.1.down_down hg.2) _

lemma highBits_highBits (h : ∀ᶠ i in S.U, (Y i).Shorter (X i))
    (g : ∀ᶠ i in S.U, (Z i).Shorter (Y i)) (a : C.Deck X) :
    C.highBits Z (C.highBits Y a) = C.highBits Z a := by
  unfold highBits
  rw [← C.back_comp]; exact C.back_congr ((h.and g).mono fun _ hg => hg.1.up_up hg.2) _

lemma bits_switch (h : ∀ᶠ i in S.U, (X i).Quad (Y i) (Z i) (W i)) (a : C.Deck X) :
    C.highBits Z (C.lowBits Y a) = C.lowBits Z (C.highBits W a) :=
  C.beck (h.mono fun _ hi => hi.exact) a

lemma window_high_low (h : ∀ᶠ i in S.U, Y i ≤ X i) (a : C.Deck X) :
    C.window Y a = C.highBits Y (C.lowBits (fun i => (X i).low (Y i).hi) a) :=
  (C.bits_switch (h.mono fun _ hi => DigitBand.quad_window hi) a).symm

lemma window_lo (h : ∀ᶠ i in S.U, Y i ≤ X i ∧ (Y i).lo = (X i).lo) (a : C.Deck X) :
    C.window Y a = C.lowBits Y a :=
  ((C.bits_switch (h.mono fun _ hi => DigitBand.quad_lo hi.1 hi.2) a).symm).trans
    (C.highBits_self _)

lemma window_hi (h : ∀ᶠ i in S.U, Y i ≤ X i ∧ (Y i).hi = (X i).hi) (a : C.Deck X) :
    C.window Y a = C.highBits Y a :=
  ((C.bits_switch (h.mono fun _ hi => DigitBand.quad_hi hi.1 hi.2) a).symm).trans
    (congrArg _ (C.lowBits_self _))

lemma window_self (a : C.Deck X) : C.window X a = a :=
  (C.window_lo (.of_forall fun _ => ⟨le_rfl,rfl⟩) a).trans (C.lowBits_self a)

lemma window_low (c : ι → I → ℤ) (a : C.Deck X) :
    C.window (fun i => (X i).low (c i)) a = C.lowBits _ a :=
  C.window_lo (.of_forall fun _ => ⟨DigitBand.low_le _ _,rfl⟩) a

lemma window_high (c : ι → I → ℤ) (a : C.Deck X) :
    C.window (fun i => (X i).high (c i)) a = C.highBits _ a :=
  C.window_hi (.of_forall fun _ => ⟨DigitBand.high_le _ _,rfl⟩) a

lemma window_window (h : ∀ᶠ i in S.U, Y i ≤ X i) (g : ∀ᶠ i in S.U, Z i ≤ Y i)
    (a : C.Deck X) : C.window Z (C.window Y a) = C.window Z a := by
  have q := (h.and g).mono fun i hg => DigitBand.quad_nested hg.1 hg.2
  rw [window, window, C.bits_switch q,
    C.lowBits_lowBits (q.mono fun _ hi => hi.wz) (g.mono fun _ hi => (DigitBand.finish hi).widths.lo),
    C.highBits_highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _)) (q.mono fun _ hi => hi.wx)]
  rfl

lemma lowBits_grade (p : ∀ i, (X i).Parts (Y i) (Z i)) (a : C.Deck X) :
    C.lowBits Y a = C.gradeQ (fun i => (p i).split) (fun i => (p i).good) a := by
  simp only [C.gradeQ_eq, DigitBand.Parts.proj]
  rfl

lemma highBits_grade (p : ∀ i, (X i).Parts (Y i) (Z i)) (a : C.Deck X) :
    C.highBits Z a = C.gradeK (fun i => (p i).split) (fun i => (p i).good) a := by
  simp only [C.gradeK_eq, DigitBand.Parts.incl]
  rfl

lemma size_cut (c : ι → I → ℤ) (a : C.Deck X) :
    C.size (C.window (fun i => (X i).low (c i)) a) +
    C.size (C.window (fun i => (X i).high (c i)) a) = C.size a := by
  rw [window_low, window_high]
  exact C.size_bits (.of_forall fun _ => (DigitBand.cut _ _).widths) a

lemma size_window (h : ∀ᶠ i in S.U, Y i ≤ X i) (a : C.Deck X) :
    C.size (C.window Y a) =
      C.size (C.window (fun i => (X i).low (Y i).hi) a) -
        C.size (C.window (fun i => (X i).low (Y i).lo) a) := by
  let lo := fun i => (Y i).lo
  let hi := fun i => (Y i).hi
  have t := C.size_bits (h.mono fun i g => (DigitBand.finish g).widths)
    (C.highBits (fun i => (X i).high (Y i).lo) a)
  rw [C.highBits_highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _))
    (h.mono fun i g => (DigitBand.finish g).widths.hi), ← window, ← window_high, ← window_high] at t
  linear_combination t + C.size_cut lo a - C.size_cut hi a

lemma window_top :
    C.window Y (⊤ : C.Deck X) = ⊤ := by
  rw [window, lowBits, highBits, C.back_top_injective, C.forward_top]
  exact .of_forall fun _ => (DigitBand.Shorter.of_le (DigitBand.high_le _ _)).inj

lemma window_bot (h : ∀ᶠ i in S.U, Y i ≤ X i) :
    C.window Y (⊥ : C.Deck X) = ⊥ := by
  rw [window, lowBits, highBits, C.back_bot]
  exact C.forward_bot_surjective (h.mono fun _ g => (DigitBand.finish g).widths.lo.surj)

lemma window_mono : Monotone (C.window Y : C.Deck X → _) :=
  (C.forward_mono _).comp (C.back_mono _)

variable {C} {H : Type} [Finite H]

section

variable {X' : ι → DigitBand H} [S.Slender X']
  {Y' : ι → DigitBand H} [S.Slender Y']
  {f : ∀ i, Labels (X i) →+ Labels (X' i)}
  {g : ∀ i, Labels (Y i) →+ Labels (Y' i)}
  {a : C.Deck X} {a' : C.Deck X'}

lemma Map.lowBits (h : C.Map f a a')
    (hc : ∀ᶠ i in S.U, (down (X' i) (Y' i)).comp (f i) = (g i).comp (down (X i) (Y i))) :
    C.Map g (C.lowBits Y a) (C.lowBits Y' a') :=
  C.arrow_forward_iff.mpr (((C.arrow_forward ..).comp h).congr' hc)

lemma Map.highBits (h : C.Map f a a')
    (hc : ∀ᶠ i in S.U, (f i).comp (up (Y i) (X i)) = (up (Y' i) (X' i)).comp (g i)) :
    C.Map g (C.highBits Y a) (C.highBits Y' a') :=
  C.arrow_back_iff.mpr ((h.comp (C.arrow_back ..)).congr' hc)

end

section

variable {J K : ι → Region} [S.Brief J] [S.Brief K]
  {a : C.Obj (fun i => Columns I (J i))}
  {a' : C.Obj (fun i => Columns H (J i))}

lemma Map.pane_opP {M : ι → Matrix H I (PadicInt Digit.val)}
    (h : C.Map (fun i => opP (J i) (M i)) a a') :
    C.Map (fun i => opP (K i) (M i)) (C.pane K a) (C.pane K a') := by
  refine (Map.highBits (g := fun i => opP ((J i).high (K i).lo) (M i)) h ?_).lowBits ?_
  · exact .of_forall fun _ => AddMonoidHom.ext fun _ => (rise_opP ..).symm
  · exact .of_forall fun _ => AddMonoidHom.ext (fall_opP _ _ _)

lemma Map.pane_opZ {M : ι → Matrix H I ℤ}
    (h : C.Map (fun i => opZ (J i) (M i)) a a') :
    C.Map (fun i => opZ (K i) (M i)) (C.pane K a) (C.pane K a') := by
  simp only [← opP_int] at *
  exact Map.pane_opP h

end

end LabelOperators

end OAI.NumberTheory.Transcendence.PeriodBounds
