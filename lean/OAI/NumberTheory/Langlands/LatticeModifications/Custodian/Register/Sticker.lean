module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Temperature
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Price stickers

A sticker (price tag) is salable and thick at the quoted fee; and
is a full plate there if the register is printable and there is room
for the fee.

The choice here ensures salability and thickness at **every** year,
even when quoting any fee with no assumptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y Z : Wire g}

namespace Register

variable {S : Type*} (p : Register U g S X) (L : Shelves g)

def slice (t : ℝ) : Plate g X :=
  fun i => Depths.D ((p.acct i).stall.width * t) _

structure Sticker (a : S → ℝ) (E : Plate g X) : Prop where
  sal (i) : (L i).sal (E i)
  thick (t : ℝ) : (∀ s, a s ≤ t) → p.slice t ≤ E

/-- Full plates can be chosen to be stickers. -/
def Printable : Prop :=
  ∀ {a}, p.crate.Room a → ∃ E, p.Sticker L a E ∧ p.Full a E

def sticker (a : S → ℝ) : Plate g X :=
  open Classical in
  if h : ∃ E, p.Sticker L a E ∧ p.Full a E then h.choose else ⊤

lemma isSticker (a : S → ℝ) : p.Sticker L a (p.sticker L a) := by
  unfold sticker
  split
  · rename_i h; exact h.choose_spec.1
  · exact ⟨fun i => (L i).top _, fun _ _ => le_top⟩

lemma sticker_sal (a : S → ℝ) (i) : (L i).sal (p.sticker L a i) :=
  (p.isSticker L a).sal i

lemma sticker_thick {a : S → ℝ} {t : ℝ} (h : ∀ s, a s ≤ t) :
    p.slice t ≤ p.sticker L a :=
  (p.isSticker L a).thick _ h

lemma slice_zero : p.slice 0 = ⊤ := by
  funext i
  change Depths.D (_ * 0) _ = ⊤
  rw [mul_zero, Depths.D_zero]

lemma sticker_zero : p.sticker L 0 = ⊤ := by
  apply top_unique
  rw [← p.slice_zero]
  exact p.sticker_thick L fun _ => le_rfl

lemma Printable.full {p : Register U g S X} {L : Shelves g} (hp : p.Printable L)
    {a} (ha : p.crate.Room a) :
    p.Full a (p.sticker L a) := by
  rw [sticker, dite_eq_left (hp ha)]
  exact (hp ha).choose_spec.2

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
