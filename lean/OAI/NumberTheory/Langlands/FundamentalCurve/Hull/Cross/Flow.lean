module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Gear

/-!
# Transporting the crossing wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]
variable {I J : Type} (L : Matrix (Fin 2) n ℤ)

def move (r : Batch I J) (i : I × J) : n → P :=
  r.loc i ᵥ* mp L

namespace Gear
open Matrix

variable {b : Bundle n X} (z : Gear b)
    [PhaseLaws] (B : Mat) (r s : Batch I J)

include z in
lemma move_scalar (i j) :
    wire B 0 r s j i • b.V (move L r i) =
    wire (B + L*b.T*Lᵀ) 0 r s j i • b.V (move L s j) := by
  unfold wire
  split
  case isFalse => simp
  rename_i hl
  have h := z.valid.deck (mp Lᵀ *ᵥ r.loc i) (hl.mulVec Lᵀ)
  rw [deck_pull _ _ _ hl, transpose_transpose, mulVec_zero, mulVec_sub, add_sub_cancel,
    mp_transpose, mulVec_transpose, mulVec_transpose] at h
  unfold move
  have g := deck_mul B (L*b.T*Lᵀ) 0 0 (s.loc j - r.loc i) (r.loc i)
  rw [add_zero] at g
  rw [← h, smul_smul, g, div_mul_eq_mul_div]

variable [Fintype I] [Fintype J]

lemma move_flow :
    (z.sleeve (move L r)).hom ≫ₐ
      (Col.copies (I × J) X).lin (Col.copies (I × J) X) (Space.scalar X) (of (wire B 0 r s)) =
    wireMap z.T (z.A 0) (B + L*b.T*Lᵀ) 0 r s ≫ₐ (z.sleeve (move L s)).hom := by
  apply (Col.copies _ _).ext_in
  intro j
  rw [Mor.seq_assoc, Pack.lin_proj, Mor.seq_sum, Mor.seq_assoc, sleeve_proj,
    ← Mor.seq_assoc (wireMap ..), wireMap, bipro.matrix_proj,
    bipro.desc, Mor.sum_seq]
  refine Finset.sum_congr (by ext; simp) ?_
  intro i _
  rw [← Mor.seq_assoc, sleeve_proj, Mor.seq_assoc, Mor.seq_assoc, of_apply, z.scalar,
    ← Space.smul_eq, z.move_scalar, Mor.seq_assoc, Space.nat]
  simp [Space.smul_eq]

end Gear

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
