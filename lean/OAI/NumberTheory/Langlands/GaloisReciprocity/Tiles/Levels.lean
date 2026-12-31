module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Texture

/-!
# Drum power levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

variable {A X Y : Alphabet}

namespace Drum

variable (D : Drum A)

private theorem pos (X : Alphabet) : 0 < (Nat.card X : ℝ) :=
  Nat.cast_pos.mpr Nat.card_pos

theorem level_nonneg (X : Alphabet) : 0 ≤ D.level X :=
  mul_nonneg (sq_nonneg _) (log_nonneg (by exact_mod_cast Nat.card_pos (α := X)))

theorem level_le (p : Port X Y) : D.level X ≤ D.level Y := by
  refine mul_le_mul_of_nonneg_left (log_le_log (pos _) (Nat.cast_le.mpr ?_)) (sq_nonneg _)
  exact Nat.card_le_card_of_surjective p.get (fun x => ⟨_, p.get_put (Classical.arbitrary _) x⟩)

theorem level_prod (X Y : Alphabet) :
    D.level (X.prod Y) = D.level X + D.level Y := by
  have : Nat.card (X.prod Y) = _ := Nat.card_prod X Y
  unfold level
  rw [this, Nat.cast_mul, log_mul (pos X).ne' (pos Y).ne', mul_add]

theorem f_nonneg : 0 ≤ D.f := D.level_nonneg _

theorem l_nonneg : 0 ≤ D.l := D.level_nonneg _

theorem l_le : D.l ≤ D.f := D.level_le D.root

theorem core_le : D.level D.core ≤ D.f := D.level_le (.left ..)

theorem bonus_le : D.level D.bonus ≤ D.f := D.level_le (.right ..)

variable {D} {s : Side} {q : ℕ}

theorem Size.power (h : D.Size q s X) :
    q * D.level X + (copies q s - 1 : ℝ) * D.level D.bonus =
      copies q s * D.f - D.l := by
  have r : q * D.level X + D.level D.coarse = copies q s * D.level D.core := by
    have e := congrArg (fun n : ℕ => log (n : ℝ)) h
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      log_mul (pow_pos (pos X) _).ne' (pos _).ne', log_pow, log_pow] at e
    unfold level
    linear_combination D.amp^2*e
  rw [f, l, D.level_prod, D.level_prod D.coarse D.bonus]
  linear_combination r

theorem Size.high (h : D.Size q .high X) : q * D.level X = D.f - D.l := by
  simpa [copies] using h.power

end Drum

variable {L : Mill} {D : Drum A} {s : Side} {b : Band}

namespace Stroke

variable (x : Stroke L D s b)

def level : ℝ := D.level x.X

theorem level_nonneg : 0 ≤ x.level := D.level_nonneg _

theorem level_le : x.level ≤ D.f := D.level_le (x.read (Classical.arbitrary _))

end Stroke

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
