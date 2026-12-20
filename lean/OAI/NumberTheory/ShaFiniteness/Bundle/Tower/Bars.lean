module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Shift

/-!
# Bars for constructing towers

The reconstruction in `Bundle.Tower.Build` uses `Tower.Bars` as input:
bar objects (including when reversed; zero in that case), trim and slide,
functoriality and short exact sequences. `Bars.shift` is a composite operation
slide-then-trim; using this everywhere avoids dependent changes of endpoints.

Also, a `Tower.Frame` is a chain of lattices in an already realized tower,
with models for its windows. Examples:

* `T.frame` (bars of a Tower `T`), with underlying `T.bars`.
* `L.frame` (windows on shifts of a lattice `L`), with underlying `L.bars`.

This abstraction will let us do lifting arguments once for both cases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion}

/-- Two-parameter bar system. -/
structure Bars (M : H.Motion) where
  bar : ℝ → ℝ → H.Obj
  trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) : bar a b ⟶ₒ bar c d
  trim_self {a b} (x : bar a b) : trim le_rfl le_rfl x = x
  inj {a b c} (h : c ≤ a) : Function.Injective (trim h (le_refl b))
  surj {a b d} (h : d ≤ b) : Function.Surjective (trim (le_refl a) h)
  exact {a b c} (h : a ≤ b) (k : b ≤ c) :
    (trim h (le_refl c)).range = (trim (le_refl a) k).ker
  -- The degenerate-bar condition follows at a=b by exactness,
  -- then also for b≤a by surjectivity.
  shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) : bar a b → bar c d
  semi_shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) :
    M.Semi s _ _ (shift s ha hb)
  shift_zero {a b c d} (ha : c ≤ a+0) (hb : d ≤ b+0) (x : bar a b) :
    shift 0 ha hb x = trim (by simpa using ha) (by simpa using hb) x
  shift_shift (s t) {a b c d e f} (ha : c ≤ a+s) (hb : d ≤ b+s)
      (hc : e ≤ c+t) (hd : f ≤ d+t) (x : bar a b) :
    shift t hc hd (shift s ha hb x) =
      shift (s+t) (by linarith) (by linarith) x

/-- A frame in an actual Tower, with convenient models of all bars. -/
structure Frame (T : Tower M) where
  lat : ℝ → T.Lat
  anti : Antitone lat
  down (a s) : (lat a).down s = lat (a+s)
  pane (a b) : (lat a).Pane (lat b)
  trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) : (pane a b).obj ⟶ₒ (pane c d).obj
  trim_q {a b c d} (ha : c ≤ a) (hb : d ≤ b) (x) :
    trim ha hb ((pane a b).q x) = (pane c d).q ⟨_, anti ha x.property⟩
  shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) :
    (pane a b).obj → (pane c d).obj
  semi_shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) :
    M.Semi s _ _ (shift s ha hb)
  shift_q (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    shift s ha hb ((pane a b).q x) = (pane c d).q
      ⟨T.roll s x.val, anti ha (by
        rw [← down]
        exact Lat.roll_mem_down.mpr x.property)⟩

variable {T : Tower M}
variable {a b c d e f s t : ℝ}

attribute [simp] Bars.trim_self Bars.shift_zero Frame.trim_q Frame.shift_q

namespace Bars
variable (B : Bars M)

theorem shift_congr (ha : c ≤ a+s) (hb : d ≤ b+s) (h : s = t) :
    B.shift s ha hb = B.shift t (h ▸ ha) (h ▸ hb) := by subst s; rfl

theorem trim_eq (ha : c ≤ a) (hb : d ≤ b) (x) :
    B.trim ha hb x = B.shift 0 (by simpa using ha) (by simpa using hb) x := by simp

theorem trim_shift (s) (ha : c ≤ a+s) (hb : d ≤ b+s)
    (hc : e ≤ c) (hd : f ≤ d) (x) :
    B.trim hc hd (B.shift s ha hb x) = B.shift s (hc.trans ha) (hd.trans hb) x := by
  rw [trim_eq, shift_shift, B.shift_congr _ _ (add_zero _)]

theorem shift_trim (s) (ha : c ≤ a) (hb : d ≤ b)
    (hc : e ≤ c+s) (hd : f ≤ d+s) (x) :
    B.shift s hc hd (B.trim ha hb x) = B.shift s (by linarith) (by linarith) x := by
  rw [trim_eq, shift_shift, B.shift_congr _ _ (zero_add _)]

theorem trim_trim (ha : c ≤ a) (hb : d ≤ b) (hc : e ≤ c) (hd : f ≤ d) (x) :
    B.trim hc hd (B.trim ha hb x) = B.trim (hc.trans ha) (hd.trans hb) x := by
  rw [trim_eq, shift_trim, shift_zero]

theorem zero (h : b ≤ a) (x : B.bar a b) : x = 0 := by
  obtain ⟨x, rfl⟩ := B.surj h x
  have hx : x ∈ (B.trim le_rfl le_rfl).ker := by
    rw [← B.exact le_rfl le_rfl, Obj.Hom.mem_range]
    exact ⟨x, B.trim_self x⟩
  rw [Obj.Hom.mem_ker, B.trim_self] at hx
  rw [hx, map_zero]

@[simp] theorem shift_add (s) (ha : c ≤ a+s) (hb : d ≤ b+s) (x y) :
    B.shift s ha hb (x + y) = B.shift s ha hb x + B.shift s ha hb y :=
  map_add (⟨_, Motion.as_src.mp (B.semi_shift s ha hb)⟩ : _ ⟶ₒ _) x y

end Bars

namespace Frame
variable (F : Frame T)

theorem roll_mem (s) {x : T} (hx : x ∈ F.lat a) : T.roll s x ∈ F.lat (a+s) := by
  rw [← F.down, Lat.roll_mem_down]
  exact hx

@[implicit_reducible] def bars : Bars M where
  bar a b := (F.pane a b).obj
  trim := F.trim
  trim_self {a b} x := by
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    exact F.trim_q le_rfl le_rfl x
  inj {a b c} h := by
    rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
    intro x
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    rw [Obj.Hom.mem_ker, trim_q, Lat.Pane.ker, Cut.mem_bot, Lat.Pane.ker]
    exact fun h ↦ h
  surj {a b d} h x := by
    obtain ⟨x, rfl⟩ := (F.pane a d).surj x
    exact ⟨_, F.trim_q le_rfl h x⟩
  exact {a b c} h k := by
    ext z
    rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (F.pane b c).surj x
      rw [trim_q, trim_q, Lat.Pane.ker]
      exact x.property
    · obtain ⟨x, rfl⟩ := (F.pane a c).surj z
      rw [trim_q, Lat.Pane.ker]
      exact fun hx ↦ ⟨_, F.trim_q h le_rfl ⟨_, hx⟩⟩
  shift := F.shift
  semi_shift := F.semi_shift
  shift_zero {a b c d} ha hb x := by
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    simp
  shift_shift s t {a b c d e f} ha hb hc hd x := by
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    simp only [shift_q, roll_roll]

end Frame

/-- Standard frame on suffixes. -/
@[implicit_reducible] def frame (T : Tower M) : T.Frame where
  lat := T.tail
  anti := T.tail_anti
  down := Lat.tail_down
  pane := T.tailPane
  trim := T.trim
  trim_q ha hb x := T.trim_see ha hb x
  shift s _ _ _ _ ha hb x := T.trim ha hb (T.slide s _ _ x)
  semi_shift s _ _ _ _ ha hb := (T.semi_slide s _ _).post (T.trim ha hb).isHom
  shift_q s _ _ _ _ ha hb x := by
    change T.trim _ _ (T.slide _ _ _ (T.see _ _ x)) = _
    erw [slide_see, trim_see]
    rfl

@[implicit_reducible] def bars (T : Tower M) : Bars M := T.frame.bars

@[simp] theorem bars_shift_see (s) (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    T.bars.shift s ha hb (T.see a b x) =
      T.see c d ⟨_, T.anti ha (T.roll_mem s x.property)⟩ :=
  T.frame.shift_q s ha hb x

namespace Lat
variable {L K P Q : T.Lat}

def shiftWin (s : ℝ) (ha : L.down s ≤ P) (hb : K.down s ≤ Q)
    (x : L.window K) : P.window Q :=
  trim ha hb (L.rollWin K s x)

theorem semi_shiftWin (s) (ha : L.down s ≤ P) (hb : K.down s ≤ Q) :
    M.Semi s _ _ (shiftWin s ha hb) :=
  (L.semi_rollWin K s).post (trim ha hb).isHom

@[simp] theorem shiftWin_cls (s) (ha : L.down s ≤ P) (hb : K.down s ≤ Q) (x) :
    shiftWin s ha hb (L.cls K x) = P.cls Q ⟨_, ha (roll_mem_down.mpr x.property)⟩ := by
  rw [shiftWin, rollWin_cls, trim_cls]

theorem shiftWin_zero (ha : L.down 0 ≤ P) (hb : K.down 0 ≤ Q) (x) :
    shiftWin 0 ha hb x = trim (by simpa using ha) (by simpa using hb) x := by
  obtain ⟨x, rfl⟩ := L.cls_surj K x
  simp

theorem down_trans {R : T.Lat} (h : L.down s ≤ P) (k : P.down t ≤ R) :
    L.down (s+t) ≤ R := by rw [← down_down]; exact (down_mono _ h).trans k

theorem shiftWin_shiftWin {R S : T.Lat} (s t)
    (ha : L.down s ≤ P) (hb : K.down s ≤ Q)
    (hc : P.down t ≤ R) (hd : Q.down t ≤ S) (x) :
    shiftWin t hc hd (shiftWin s ha hb x) =
      shiftWin (s+t) (down_trans ha hc) (down_trans hb hd) x := by
  obtain ⟨x, rfl⟩ := L.cls_surj K x
  simp only [shiftWin_cls, roll_roll]

variable (L : T.Lat)

theorem down_down_le (h : c ≤ a+s) : (L.down a).down s ≤ L.down c := by
  rw [down_down]; exact L.down_anti h

/-- Rebased frame, using windows along shifts of `L`. -/
@[implicit_reducible] def frame : Frame T where
  lat := L.down
  anti := L.down_anti
  down := L.down_down
  pane a b := (L.down a).pane (L.down b)
  trim ha hb := trim (L.down_anti ha) (L.down_anti hb)
  trim_q _ _ x := trim_cls _ _ x
  shift s _ _ _ _ ha hb := shiftWin s (L.down_down_le ha) (L.down_down_le hb)
  semi_shift _ _ _ _ _ _ _ := semi_shiftWin _ _ _
  shift_q _ _ _ _ _ _ _ _ := shiftWin_cls _ _ _ _

@[implicit_reducible] def bars : Bars M := L.frame.bars

theorem bars_shift (s) (ha : c ≤ a+s) (hb : d ≤ b+s) :
    L.bars.shift s ha hb = shiftWin s (L.down_down_le ha) (L.down_down_le hb) :=
  rfl

end OAI.NumberTheory.ShaFiniteness.Tower.Lat
