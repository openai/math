module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Debit
public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Barrier

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

open Real

namespace Barrier

def length (t : ℝ) := √(t^2 + 1)

/-- Tilt fee at slope t. -/
def fee (t : ℝ) := (1 + t / length t)/2

variable {t d : ℝ}

lemma shorter (t : ℝ) : |t| < length t := by unfold length; cash

lemma floor_one (t : ℝ) : 1 ≤ length t := by unfold length; cash

lemma fee_pos : 0 < fee t := by
  unfold fee length
  cash

lemma cheap (ht : 0 < t) : fee (-t) ≤ 1/t := by
  unfold fee length
  rw [neg_sq]
  cash

private lemma length_dist (hd : 0 ≤ d) : |length (t+d) - length t| ≤ d := by
  have a := shorter t
  have b := shorter (t+d)
  unfold length at *
  cash

lemma lipschitz (hd : 0 ≤ d) : fee (t+d) ≤ fee t + d := by
  have e := length_dist (t := t) hd
  unfold fee
  have h : |t / length t| ≤ 1 := by cash [shorter t]
  cash [shorter t, floor_one t, floor_one (t+d)]

lemma both (t : ℝ) (hd : 0 ≤ d) : fee (t+d) + fee (-t+d) ≤ 1 + 2*d := by
  have e : fee t + fee (-t) = 1 := by
    unfold fee length
    rw [neg_sq]; ring
  cash [lipschitz (t := t) hd,lipschitz (t := -t) hd]

lemma flank (l : Line) (t : ℝ) :
    flankFee (l.tilt T t).f (l.tilt T t).v = fee t := by
  rw [flankFee, WithLp.prod_norm_eq_of_L2]
  change (1 + t / √(‖t‖^2 + ‖(1:ℝ)‖^2))/2 = fee t
  simp [fee, length]

lemma buy [Angular P] [Finite β] (T : Tripods S)
    (x : Desk P α) (l : Line) (t : ℝ) (f : α → β) :
    ∃ y, Debit x y id (fee t * log (Nat.card β)) ∧ Barrier T y l t f := by
  obtain ⟨y,k,b⟩ := Debit.flank x _ _ (l.tilt T t).ne f
  rw [flank] at k
  have := x.nonempty
  refine ⟨y,k.mono (mul_le_mul_of_nonneg_left ?_ fee_pos.le),b⟩
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective))

end Barrier

end OAI.NumberTheory.RankCircuits.Sharp
