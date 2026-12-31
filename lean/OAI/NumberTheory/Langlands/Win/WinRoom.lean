module

public import OAI.NumberTheory.Langlands.Win.Clock.WinClock
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.BTDefs

/-!
# Rooms for shiftable windows

A room is a complete BT space whose windows are subobject lattices of the segments X a b.
Paper 7 Wave, wave-ranks / wave-strips.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

variable {C : Ac.{0}} [Abel C] [Measured C] {X : Win C}

/-- A BT space realizing a window.

Negative widths [a,b] here are clamped to [a,a] (both correspond to singleton lattices).
-/
structure Room (c : Clock X) (r : ℝ) where
  law : Law X r
  Pt : Type
  [zero : Zero Pt]
  [lattice : Lattice Pt]
  [ranked : Ranked Pt]
  [bt : BT Pt]
  [metric : MetricSpace Pt]
  [btMetric : BTMetric Pt]
  [complete : CompleteSpace Pt]
  [rankCC : RankCC Pt]
  rk_zero : rk (0 : Pt) = 0
  mass : BT.mass Pt = r
  lift : ∀ {a b}, Sb (X a b) → Pt
  cut : ∀ a b, Pt → Sb (X a b)
  rk_lift : ∀ {a b} (U : Sb (X a b)), rk (lift U) = r * a + rk U
  lift_le : ∀ {a b} {U V : Sb (X a b)}, lift U ≤ lift V ↔ U ≤ V
  cut_lift : ∀ {a b} (U : Sb (X a b)), cut a b (lift U) = U
  lift_cut : ∀ a b x, lift (cut a b x) = x ⊓ BT.shift 0 b ⊔ BT.shift 0 a
  lift_push : ∀ {a b d e}, a ≤ d → b ≤ e → ∀ U,
    lift ((X.ch a b d e).push U) = lift U ⊔ BT.shift 0 d
  lift_pull : ∀ {a b d e}, a ≤ d → b ≤ e → a ≤ b → ∀ U,
    lift ((X.ch a b d e).pull U) = lift U ⊓ BT.shift 0 b
  lift_move : ∀ s {a b} (U : Sb (X a b)), lift (c.move s U) = BT.shift (lift U) s

attribute [instance] Room.zero Room.lattice Room.ranked Room.bt Room.metric Room.btMetric
  Room.complete Room.rankCC

attribute [simp] Room.rk_zero Room.cut_lift Room.lift_le

instance {c : Clock X} {r : ℝ} : CoeSort (Room c r) Type := ⟨Room.Pt⟩

/-- Existence of rooms. -/
class RoomAPI : Prop where
  nonempty {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] {X : Win C}
    (c : Clock X) {r : ℝ} (h : Law X r) : Nonempty (Room c r)

end OAI.NumberTheory.Langlands.Win
