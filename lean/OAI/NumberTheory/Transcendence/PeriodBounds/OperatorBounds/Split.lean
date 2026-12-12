module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber
import OAI.NumberTheory.Transcendence.MumfordTate.F.Spectral
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Splittings over the coefficient field

`InMat` APIs adapting MumfordTate.F.Spectral extending a column set,
Shared.Rank descent, and Groups.RationalPoint rational inverses
(and Schanuel.Presentation.Operations splitting definition).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.InMat

open Matrix OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {X Y Z : Type} {A : Matrix Y X ℂ} {K : Subfield ℂ}

lemma rows {B : Matrix Z X ℂ} (h : InMat K A) (k : InMat K B) :
    InMat K (fromRows A B) := by
  rintro (x|x) y
  · exact h x y
  · exact k x y

lemma cols {B : Matrix Y Z ℂ} (h : InMat K A) (k : InMat K B) :
    InMat K (fromCols A B) := by
  rintro x (y|y)
  · exact h x y
  · exact k x y

lemma cast (A : Matrix Y X K) : InMat K (A.map K.subtype) := fun i j => (A i j).property

def down (h : InMat K A) : Matrix Y X K := Matrix.of fun i j => ⟨_, h i j⟩

@[simp] lemma map_down (h : InMat K A) : h.down.map K.subtype = A := rfl

variable [Fintype X] [Fintype Y]

lemma rank_down (h : InMat K A) : h.down.rank = A.rank :=
  (Matrix.rank_map h.down K.subtype).symm

lemma inj_down (h : InMat K A) : Function.Injective h.down.mulVec ↔ Inj A :=
  (Matrix.injective_mulVec_map_iff h.down K.subtype).symm

lemma surj_down (h : InMat K A) : Function.Surjective h.down.mulVec ↔ Surj A :=
  (Matrix.surjective_mulVec_map_iff h.down K.subtype).symm

lemma solve (h : InMat K A) {y : Y → ℂ} (hy : ∀ i, y i ∈ K) (hs : ∃ x, A *ᵥ x = y) :
    ∃ x, (∀ j, x j ∈ K) ∧ A *ᵥ x = y := by
  obtain ⟨x,e⟩ := (Matrix.mem_range_map_iff h.down K.subtype (fun i => ⟨_,hy i⟩)).1 hs
  refine ⟨_,fun j => (x j).property,?_⟩
  change h.down *ᵥ _ = _ at e
  change h.down.map K.subtype *ᵥ (K.subtype ∘ x) = _
  funext i
  rw [← RingHom.map_mulVec, e]
  rfl

omit [Fintype X] [Fintype Y] in
private lemma rat : InMat K A ↔ Groups.IsRationalPoint K A := by
  rw [Groups.isRationalPoint_matrix_iff_range]
  exact ⟨fun h => ⟨h.down,rfl⟩, by rintro ⟨_,rfl⟩; exact cast _⟩

lemma left [DecidableEq X] (h : InMat K A) (hi : Inj A) :
    ∃ B : Matrix X Y ℂ, InMat K B ∧ B * A = 1 := by
  simp only [rat]
  exact (rat.mp h).exists_leftInverse hi

lemma right [DecidableEq Y] (h : InMat K A) (hs : Surj A) :
    ∃ B : Matrix X Y ℂ, InMat K B ∧ A * B = 1 := by
  simp only [rat]
  exact (rat.mp h).exists_rightInverse hs

lemma of_inverse [DecidableEq X] [DecidableEq Y] (h : InMat K A) {B : Matrix X Y ℂ}
    (l : B * A = 1) (r : A * B = 1) : InMat K B := by
  obtain ⟨C,hC,e⟩ := h.left (Inj.of_left l)
  have : B = C := by rw [← Matrix.one_mul B, ← e, Matrix.mul_assoc, r, Matrix.mul_one]
  exact this.symm ▸ hC

lemma nonsing_inv [DecidableEq X] {M : Matrix X X ℂ} (h : InMat K M) : InMat K M⁻¹ := by
  by_cases hu : IsUnit M.det
  · exact h.of_inverse (M.nonsing_inv_mul hu) (M.mul_nonsing_inv hu)
  rw [nonsing_inv_apply_not_isUnit _ hu]
  exact zero

variable [Fintype Z]
open Fintype

lemma complete_cols [DecidableEq (Z ⊕ X)] [DecidableEq Y] (h : InMat K A)
    (hi : Inj A) (hz : card Z + card X = card Y) :
    ∃ (B : Matrix Y Z ℂ) (C : Matrix (Z ⊕ X) Y ℂ),
      InMat K B ∧ InMat K C ∧ (fromCols B A) * C = 1 ∧ C * (fromCols B A) = 1 := by
  obtain ⟨B,s⟩ := OAI.NumberTheory.Transcendence.MumfordTate.F.extend_range (u := Z) h.down ⊤ le_top (by
    simp [h.rank_down, (injective_mulVec_iff_rank A).1 hi, ← hz, add_comm])
  rw [range_fromCols, sup_comm, ← range_fromCols] at s
  have surj : Surj (fromCols (B.map K.subtype) A) := by
    rw [show A = h.down.map K.subtype from rfl, ← fromCols_map]
    exact (surjective_mulVec_map_iff ..).2 (LinearMap.range_eq_top.mp s)
  obtain ⟨C,hC,e⟩ := ((cast B).cols h).right surj
  exact ⟨_,_, cast _,hC,e,(mul_eq_one_comm_of_equiv (equivOfCardEq (by simp [hz]))).1 e⟩

lemma complete_rows [DecidableEq (Z ⊕ Y)] [DecidableEq X] (h : InMat K A)
    (hs : Surj A) (hz : card Z + card Y = card X) :
    ∃ (B : Matrix Z X ℂ) (C : Matrix X (Z ⊕ Y) ℂ),
      InMat K B ∧ InMat K C ∧ C * (fromRows B A) = 1 ∧ (fromRows B A) * C = 1 := by
  have hi : Inj Aᵀ := by rwa [Inj, injective_mulVec_iff_rank,
    rank_transpose, ← surjective_mulVec_iff_rank]
  obtain ⟨B,C,hB,hC,l,r⟩ := h.transpose.complete_cols hi hz
  refine ⟨_,_,hB.transpose,hC.transpose,?_,?_⟩
  · simpa [transpose_fromCols] using congrArg Matrix.transpose l
  · simpa [transpose_fromCols] using congrArg Matrix.transpose r

lemma exists_split (h : InMat K A) (hi : Inj A) : ∃ s : Split A, InMat K s.mat := by
  classical
  obtain ⟨B,C,-,hC,l,r⟩ := h.complete_cols (Z := Fin (card Y - card X)) hi
    (by simp [Nat.sub_add_cancel hi.card_le])
  refine ⟨⟨_,C,Surj.of_right r, Inj.of_left l, fun x => ?_⟩, hC⟩
  have e : fromCols B A *ᵥ PP.pad _ x = A *ᵥ x := by
    rw [fromCols_mulVec]
    change B *ᵥ 0 + A *ᵥ x = _
    rw [mulVec_zero, zero_add]
  rw [← e, mulVec_mulVec, r, one_mulVec]

end OAI.NumberTheory.Transcendence.PeriodBounds.InMat
