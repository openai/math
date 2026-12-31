module

public import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Layers and prefixes as raw subobjects

Formulas for graded systems of BT rooms, and compatibility with
segment morphisms. Raw lengths, no normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C : Ac.{0}} [Abel C] {X Y : Win C}
  {w v : PosReal} {t a : ℝ}

/-- Segment at base zero. -/
abbrev Raw (X : Win C) (w : PosReal) := Sb (X 0 w)

/-- Prefix through t (intended in range). -/
def edge (X : Win C) (w : PosReal) (t : ℝ) : Raw X w :=
  (X.ch 0 t 0 w).push ⊤

theorem push_edge (f : Mor X Y) (he : (f.seg 0 t).Epic)
    (ht : t ≤ w) : (f.seg 0 w).push (edge X w t) = edge Y w t := by
  rw [edge, ← Mor.seq_push, f.seg_nat le_rfl ht, Mor.seq_push,
    Mor.push_top, he.range, edge]

theorem edge_ker (h : Exact X) (ht : 0 ≤ t) (hw : t ≤ w) :
    edge X w t = (X.ch 0 w t w).pull ⊥ := by
  rw [edge, Mor.push_top, Mor.pull_bot]
  exact (h.cut ht hw).exact.range

theorem pull_edge (hx : Exact X) (hy : Exact Y) (f : Mor X Y)
    (hm : (f.seg t w).Monic) (ht : 0 ≤ t) (hw : t ≤ w) :
    (f.seg 0 w).pull (edge Y w t) = edge X w t := by
  rw [edge_ker hx ht hw, edge_ker hy ht hw, ← Mor.seq_pull, ← f.seg_nat ht le_rfl,
    Mor.seq_pull, Mor.pull_bot, hm.ker]

variable [Measured C] {c : Clock X} {d : Clock Y}

/-- Layer at offset a, intended with `Fits`. -/
def Clock.layer (c : Clock X) (a : ℝ) (v : PosReal) (U : Raw X w) : Raw X v :=
  (X.ch (0 + -a) v 0 v).push <| (X.ch _ v _ _).pull (c.move (-a) U)

/-- Segment morphism respects clocks (inclusion suffices). -/
def Sync (c : Clock X) (d : Clock Y) (f : Mor X Y) : Prop :=
  ∀ s {a b} (U : Sb (X a b)),
    (f.seg _ _).push (c.move s U) ≤ d.move s ((f.seg a b).push U)

theorem Clock.layer_mono (c : Clock X) (a : ℝ) (v : PosReal) :
    Monotone (c.layer (w := w) a v) :=
  fun _ _ h => Mor.push_mono _ (Mor.pull_mono _ (c.mono _ h))

theorem Sync.push_layer {f : Mor X Y} (hf : Sync c d f)
    (h : Fits w a v) (U : Raw X w) :
    (f.seg 0 v).push (c.layer a v U) ≤ d.layer a v ((f.seg 0 w).push U) := by
  have hs : 0 + -a ≤ 0 := by simpa using h.nonneg
  have he : v.val ≤ w.val + -a := by rw [← sub_eq_add_neg]; exact le_sub_iff_add_le'.mpr h.end_le
  rw [Clock.layer, Clock.layer, ← Mor.seq_push, f.seg_nat hs le_rfl, Mor.seq_push]
  refine Mor.push_mono _ (Mor.push_le_iff.mpr ?_)
  rw [← Mor.seq_pull, ← f.seg_nat le_rfl he, Mor.seq_pull]
  exact Mor.pull_mono _ (Mor.push_le_iff.mp (hf _ U))

theorem Sync.layer_pull {f : Mor X Y} (hf : Sync c d f)
    (h : Fits w a v) (V : Raw Y w) :
    c.layer a v ((f.seg 0 w).pull V) ≤ (f.seg 0 v).pull (d.layer a v V) :=
  Mor.push_le_iff.mp ((hf.push_layer h _).trans
    (d.layer_mono _ _ (Mor.push_le_iff.mpr le_rfl)))

namespace Room

variable {r : ℝ} (Q : Room c r)

theorem win_edge (ht : 0 ≤ t) (hw : t ≤ w) :
    Q.win w (edge X w t) = BTWin.pref 0 w t := by
  apply BTWin.ext
  rw [BTWin.val_val_pref _ ht hw, val_win, edge, Q.lift_push le_rfl hw, Q.lift_top ht,
    sup_eq_left.mpr (shift_mono le_rfl ht)]

theorem win_layer (h : Fits w a v) (U : Raw X w) :
    Q.win v (c.layer a v U) = BTWin.layer a v (Q.win w U) := by
  have hs : 0 + -a ≤ 0 := by simpa using h.nonneg
  have he : v.val ≤ w.val + -a := by rw [← sub_eq_add_neg]; exact le_sub_iff_add_le'.mpr h.end_le
  rw [Clock.layer, ← Q.cut_lift_of_le hs v.property.le he,
    Q.win_cut, Q.lift_move]
  rfl

end Room

theorem Clock.layer_strict (c : Clock X) {z : ℝ}
    {m : ∀ a b, Sb (X a b)}
    (hs : Strict X m z) (hm : ∀ s a b, c.move s (m a b) = m (a+s) (b+s))
    (h : Fits w a v) :
    c.layer a v (m 0 w) = m 0 v := by
  have hl : 0 + -a ≤ 0 := by simpa using h.nonneg
  have he : v.val ≤ w.val + -a := by rw [← sub_eq_add_neg]; exact le_sub_iff_add_le'.mpr h.end_le
  rw [Clock.layer, hm, hs.pull (hl.trans v.property.le) he, hs.push hl v.property.le]

theorem Clock.rk_layer [RoomAPI] [LengthComplete C] (c : Clock X)
    {r : ℝ} (hx : Law X r) (h : Fits w a v) (U : Raw X w) :
    rk (c.layer a v U) =
      rk (U ⊓ edge X w (a + v)) - rk (U ⊓ edge X w a) := by
  obtain ⟨Q⟩ := RoomAPI.nonempty c hx
  rw [← Q.len_win v, ← Q.len_win w, ← Q.len_win w (U ⊓ edge X w a),
    ← mul_sub, OrderIso.map_inf, OrderIso.map_inf, Q.win_layer h,
    Q.win_edge h.nonneg h.start_lt.le, Q.win_edge h.end_pos.le h.end_le]
  exact (BTWin.system (0 : Q)).len_layer h (Q.win w U)

end OAI.NumberTheory.Langlands.Win
