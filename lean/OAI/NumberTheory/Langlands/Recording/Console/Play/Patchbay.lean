module

public import OAI.NumberTheory.Langlands.Recording.Console.Board
public import OAI.NumberTheory.Langlands.Recording.Read

/-! Logarithmic cost of controlled entries. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Play

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {m : Motion I C} {L δ : ℝ}
    {A : Room I C} (z : Play m L δ A)
include z

omit [TensorMeasured C] [QLinear C] in
theorem bit_nonneg : 0 ≤ δ := (z.nonneg _).trans (z.bit (fun _ => aid _))

theorem controlled {k : ℕ} {f : A.End} (h : A.DyRect A f k) :
    m.shear _ f ≤ 10000 * (k+1 : ℝ) * δ := by
  obtain ⟨K,t,l,r,q,c,s,o,e⟩ := h
  have g := gain m L δ c z l q (fun j => ⟨(s · j), fun h => o _ _ j h⟩)
  have ef : f = A.ofRight r ≫ₛ panel A l q := by
    funext i j
    simp [e,panel,chain_apply,Room.ofRight,Mor.seq_sum,tMap_seq_tMap]
  rw [ef]
  refine (z.pay (z.bit r) g).trans ?_
  linarith only [z.bit_nonneg,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) z.bit_nonneg]

theorem controlled_sum {k N : ℕ} {f : A.End} (h : A.DySum A f N k) :
    m.shear _ f ≤ (10000 * N) * ((k+1 : ℝ) * δ) := by
  obtain ⟨K,t,g,c,hg,rfl⟩ := h
  refine (z.sum_bound (fun i => z.controlled (hg i))).trans ?_
  rw [Nat.card_eq_fintype_card,mul_assoc 10000 ((k:ℝ)+1),
    ← mul_assoc,mul_comm _ 10000]
  have := z.bit_nonneg
  gcongr

end Play

end OAI.NumberTheory.Langlands.Recording.Console
