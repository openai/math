module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token

/-!
# Badges

Countable, self-identifying names for the ordinary chips and words.
Slots, color names, lane names common with supply tokens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

/-- Chip identity in an ordinary word. -/
@[ext]
structure Badge where
  lane : ℕ
  id : ℕ
  col : Col
  q : ℚ
  pos : 0 < q
  exp : ℚ
  lower : 1/100 ≤ exp
  upper : exp ≤ 1
  deriving DecidableEq

namespace Badge

def slot (b : Badge) : ℕ := b.col.1

instance : Inhabited Badge := ⟨⟨0,0,(0,0),1,one_pos,1,by norm_num,le_rfl⟩⟩

instance : Countable Badge :=
  Function.Injective.countable
    (f := fun b : Badge => (b.lane, b.id, b.col, b.q, b.exp)) (by
      rintro ⟨⟩ ⟨⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl)

def chip (b : Badge) : Chip where
  width := b.q
  expo := b.exp
  width_pos := by exact_mod_cast b.pos
  expo_min := by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr b.lower
  expo_max := by exact_mod_cast b.upper

@[simp] theorem width_chip (b : Badge) : b.chip.width = b.q := rfl
@[simp] theorem expo_chip (b : Badge) : b.chip.expo = b.exp := rfl

def width (b : Badge) (c : Col) : ℚ := if b.col = c then b.q else 0

end Badge

abbrev Badges := Finset Badge

namespace Badges

def width (A : Badges) (c : Col) : ℚ := ∑ b ∈ A, b.width c

def slots (A : Badges) : Finset ℕ := A.image Badge.slot

def face (A : Badges) : Face := A.image Badge.col

def onSlots (A : Badges) (S : Finset ℕ) : Badges :=
  A.filter fun b => b.slot ∈ S

end Badges

end OAI.NumberTheory.Langlands.LatticeModifications
