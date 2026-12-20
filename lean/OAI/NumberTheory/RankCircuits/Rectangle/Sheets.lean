/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lanes
public import OAI.NumberTheory.RankCircuits.HX.RollOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

/-- Vertical sheets. -/
structure Liner (plain : Bool) (z : Chassis) where
  /-- Numerator -/
  v : ℝˢ → z.C.Zone z.w
  legal_v : Legal v
  /-- Denominator, relevant only when not plain. -/
  den : z.C.Zone z.w := ⊥
  le (x) : den ≤ v x := by exact bot_le

/-- Section family on lane wire.
If `plain = true`, use trivial denominator; otherwise we can work on a
quotient (as in rebasing). -/
structure Sheets (plain : Bool) extends Chassis where
  liner : Liner plain toChassis

namespace Sheets
variable {plain : Bool} (z : Sheets plain)

abbrev v := z.liner.v
abbrev den : z.C.Zone z.w := Bool.rec (motive := fun _ => z.C.Zone z.w) z.liner.den ⊥ plain
abbrev den₂ (p : HPrime) : z.H.Zone z.w :=
  Bool.rec (motive := fun _ => z.H.Zone z.w) (z.red₂ p z.liner.den) ⊥ plain

theorem den_le (x) : z.den ≤ z.v x := by
  cases plain
  · exact z.liner.le x
  · exact bot_le

theorem red_den (p : HPrime) : z.red₂ p z.den = z.den₂ p := by
  cases plain
  · rfl
  · exact z.Q.red_bot p

theorem den₂_le (p : HPrime) (x) : z.den₂ p ≤ z.red₂ p (z.v x) := by
  rw [← red_den]
  exact z.Q.red_mono p (z.den_le x)

/-- Cold section -/
abbrev V (x : ℝˢ) : z.C.Obj := ⟨z.w, z.v x, z.den, z.den_le x⟩

/-- Cold slot -/
abbrev X (s : Slot) := z.V s.mu

/-- Double-bar hot section -/
abbrev V₂ (x : ℝˢ) (p : HPrime) : z.H.Obj :=
  ⟨z.w, z.red₂ p (z.v x), z.den₂ p, z.den₂_le p x⟩

/-- Where to start slicing -/
abbrev film (x : ℝˢ) (p : HPrime) := (z.V₂ x p).rollIm (z.B/2)

/-- Hot section (middle window at the prime). -/
@[implicit_reducible] def Vy (x : ℝˢ) (p : HPrime) :=
  ((z.film x p).obj.rollIm z.B).quo

/-- Slice -/
def slice (x : ℝˢ) (p : HPrime) : (z.film x p).obj ⟶ₕ z.Vy x p :=
  ((z.film x p).obj.rollIm z.B).proj

@[legal] theorem legal_v : Legal z.v := z.liner.legal_v
@[legal] theorem legal_den₂ : Legal z.den₂ := by
  cases plain
  · change Legal (fun p => z.red₂ p z.liner.den); legal
  · change Legal (fun _ : HPrime => (⊥ : z.H.Zone z.w)); legal

@[legal] theorem legal_V : Legal (z.V) := by unfold V; legal
@[legal] theorem legal_X : Legal (z.X) := by unfold X; legal
@[legal] theorem legal_V₂ : Legal (z.V₂) := by unfold V₂; legal
@[legal] theorem legal_film : Legal (z.film) := by unfold film; legal
@[legal] theorem legal_Vy : Legal (z.Vy) := by unfold Vy; legal
@[legal] theorem legal_slice : Legal (z.slice) := by unfold slice; legal

end Sheets
end OAI.NumberTheory.RankCircuits.Square
