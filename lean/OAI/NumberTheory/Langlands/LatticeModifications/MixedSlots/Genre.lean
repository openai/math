module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan

/-!
# Width readings for mix of slots

As in `PressureRoots.Word.Genre`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall AG
open scoped Flume

namespace Piece

variable (w)

/-- Neither order changes in any slot. -/
def Ordinary := ∀ b, (w.rise b).Ordinary

lemma half_width (s : w.Face) (d : Bool) (b) (i : w.Slots b) :
    (fun j => w.half s d ⟨⟨b, i⟩, j⟩) =
      ((w.rise b).arr (s b) i).wallWidth (fun k => (w.word b).pigment i (d,k)) :=
  rfl

lemma total_width (s : w.Face) (b) (i : w.Slots b) :
    (fun j => w.total s ⟨⟨b, i⟩, j⟩) =
      ((w.rise b).arr (s b) i).wallWidth
        (((w.key b).setup S).clock.bleed ((w.word b).pigment i)) := by
  funext j
  exact Rise.sumPair_split ..

end Piece

namespace Stamp

lemma cool_iff (d : Stamp w) : (∀ i, (d.rattle.tip i).info = none) ↔ w.Ordinary :=
  ⟨fun h b i => ((d.diadem b).rattle_none (d.opens b) i).mp (h ⟨b,i⟩),
    fun h i => ((d.diadem i.1).rattle_none (d.opens i.1) i.2).mpr (h _ _)⟩

/-- For ordinary words the polar class uses simply all widths. -/
theorem ordinary [Flume] {n : ℕ} (basis : Backdrop w n)
    (d : Stamp w) (hi : n ≤ d.floor)
    (ho : w.Ordinary)
    (H : d.Header) (ok : guild.accept _ _ H) (X : d.Rig) :
    ∃ hx : H.On X.cell, ∃ ge : (1 : ℕ∞) ≤ X.O.level,
      (d.column H X hx d.book).L =
        EPicR.pull (X.farm.special.lowMap ge)
          ((w.shape w.base).widthPrice (w.total w.base)) := by
  obtain ⟨e,_⟩ := basis.epoch d hi
  have v : H.Valid := by obtain ⟨f,g,rfl⟩ := ok; exact g.valid
  have cool := d.cool_iff.mpr ho
  have hx := v.cool cool X.cell
  refine ⟨hx, e.armed.positive X, ?_⟩
  change d.polar H X hx = _
  rw [polar_eq, v.quiet_fee hx _, map_zero, add_zero, ← Farm.hrz_eq]
  intro i _ h
  rw [cool] at h
  cases h

end Stamp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
