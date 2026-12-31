module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Scope

/-!
# Board packet — exact marginals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A : Alphabet} {P : F.Plan A} {δ : ℝ}

variable {B : Alphabet}

def boardScope (P : F.Plan A) : Scope Unit P F.board where
  T i a := {
    e := fun _ => ⟨F.slot (P.cell i a), .id _, F.reduce _⟩
    weight := fun _ => fraction P i
  }

namespace Board

variable (σ : Sampler P δ)

theorem obj (f : Port A B) (Z : F.board.Flag B) :
    (boardScope P).obj f Z = P.boardPair f Z := by
  unfold Scope.obj Packet.trueObj boardScope aim Plan.boardPair
  simp_rw [Fintype.sum_unique, Beam.flag_id, FinLaw.expect_const_mul]
  rfl

theorem tick (f : Port A B) (Z : F.board.Flag B) (i) (a : σ.Ω i) :
    ((boardScope P).meter σ).tick f Z i a =
      fraction P i *
        (Score2.ind ((F.slot (P.cell i a.1)).push f (σ.cut i a.1 a.2))).pair
          ((F.reduce (P.cell i a.1)).flag Z) := by
  unfold Scope.meter Packet.tick boardScope Furnace.hit
  simp only [Fintype.sum_unique]
  rfl

variable (hs : F.SlotLaw)
include hs σ

private theorem factor (i : P.ι) (a : P.Ω i) :
    fraction P i * (F.slot (P.cell i a)).rank = fraction P i := by
  rcases (piece_nonneg σ.valid i).eq_or_lt with hi | hi
  · simp [fraction, ← hi]
  · rw [(hs.slot_rank _).mpr (by rwa [σ.valid.mass]), mul_one]

theorem right (z : F.board.Cut B) :
    (boardScope P).right z = rk z := by
  unfold Scope.right Packet.right boardScope
  simp only [Fintype.sum_unique]
  change (∑ i, (P.law i).expect fun a => fraction P i * rk ((F.reduce (P.cell i a)).cut z)) = _
  simp [hs.rk_reduce, ← mul_assoc,
    factor σ hs, ← Finset.sum_mul, σ.lot.mass]

theorem good : (boardScope P).Good δ where
  small i a := {
    nonneg := fun _ => σ.lot.nonneg i
    left := fun x => by
      have hn := mul_nonneg (show 0 ≤ δ^4 by positivity) (σ.lot.nonneg i)
      unfold boardScope Packet.left
      simp only [Fintype.sum_unique]
      change |fraction P i * rk x - fraction P i * rk x| ≤ _
      simpa
  }
  right_err z := by
    rw [right σ hs, sub_self, abs_zero]
    positivity

end Board
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
