module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.Plaques.Stone

/-!
# Orienting a mixed gallery

Slot profiles induced by words; panel syntax uniform for joint and block.
Slot data (`strings`, tags, etc.) belong on the mixed shape.
Face = addressing the slot from left/right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall

namespace Piece

variable (w)

abbrev setting := w.globe.setting
abbrev Face := (b : w.B) → w.Slots b → Bool

/-- The rise of the block word. -/
abbrev rise (b : w.B) : Rise ((w.key b).scope l) (w.Slots b) :=
  ⟨fun i => (w.word b).shape i, fun i => ((w.word b).gallery i i.2).neutral⟩

abbrev base : w.Face := fun b => (w.rise b).base
abbrev rear : w.Face := fun _ _ => true

abbrev Tags := ∀ b, (w.rise b).Tags
abbrev Sites (z : w.Tags) := ∀ b, (w.rise b).Sites (z b)
abbrev tags : w.Tags := fun b i => (w.word b).v.tag i

variable (s : w.Face)

abbrev shape : Shape (l.roster w.Slot) where
  profile i := ((w.rise i.1).shape (s i.1)).profile i.2
  neutral i := ((w.rise i.1).shape (s i.1)).neutral i.2

/-- Mixed panel via block panel. -/
abbrev panel (b) (j : ((w.rise b).shape (s b)).Panel) : (w.shape s).Panel :=
  ⟨⟨b, j.1⟩, j.2⟩

/-- Assemble panel data. -/
abbrev panels {X : Type} (f : ∀ b, ((w.rise b).shape (s b)).Panel → X) :
    (w.shape s).Panel → X := fun j => f j.1.1 ⟨j.1.2, j.2⟩

abbrev scene (z : w.Tags) : Scene (w.shape s) l.field where
  tag := w.panels s fun b => ((w.rise b).scene _ (z b)).tag

abbrev strings {z} (x : w.Sites z) : (w.scene s z).Strings :=
  fun i => Rise.strings (s i.1) (x i.1) i.2

abbrev label {z} (x : w.Sites z) : w.setting.D :=
  fun i => (x i.1 i.2).label

abbrev stone {z} (x : w.Sites z) :=
  letI := w.setting.action
  w.setting.plaques.diagram (w.label x)

/-- Restrict strings to block. -/
abbrev restrict (b : w.B) {z} (x : (w.scene s z).Strings) :
    ((w.rise b).scene (s b) (z b)).Strings :=
  fun i => x ⟨b, i⟩

lemma rankOne : (w.shape s).RankOne :=
  fun i => (w.rise i.1).rankOne (s i.1) i.2

lemma dim :
    (w.shape s).dim = ∑ b, ((w.rise b).shape (s b)).dim :=
  Fintype.sum_sigma _

end Piece

namespace Trial

variable (a : Trial w)

/-- Actual pre-limit tags. -/
abbrev tags (i : a.I) : w.Tags := fun b j => ((a.run b).v i).tag j

abbrev sites {i} (x : a.Pose i) : w.Sites (a.tags i) := fun b => (x b).pair

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
