module
public import Mathlib.Data.Matrix.Composition
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {S L R : Type*}

open Classical in
def bundle [Zero R] (A : S → Matrix L L R) : Matrix (S × L) (S × L) R :=
  of fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

open Classical in
def strand (L : Type*) [Zero R] (P : Matrix S S R) : Matrix (S × L) (S × L) R :=
  of fun i j => if i.2 = j.2 then P i.1 j.1 else 0

section Base
variable [Zero R] (A : S → Matrix L L R) (P : Matrix S S R)
variable {T : Type*} [Zero T]

lemma bundle_apply [DecidableEq S] (i j : S × L) :
    bundle A i j = if i.1 = j.1 then A i.1 i.2 j.2 else 0 := by
  unfold bundle; rw [of_apply]; congr

lemma strand_apply [DecidableEq L] (i j : S × L) :
    strand L P i j = if i.2 = j.2 then P i.1 j.1 else 0 := by
  unfold strand; rw [of_apply]; congr

lemma bundle_map (f : R → T) (hf : f 0 = 0) :
    bundle (fun s => (A s).map f) = (bundle A).map f := by
  classical
  ext; simp [bundle_apply, apply_ite f, hf]

lemma strand_map (L : Type*) (P : Matrix S S R) (f : R → T) (hf : f 0 = 0) :
    strand L (P.map f) = (strand L P).map f := by
  classical
  ext; simp [strand_apply, apply_ite f, hf]

lemma bundle_comp [DecidableEq S] :
    bundle A = Matrix.comp _ _ _ _ _ (diagonal A) := by
  ext i j; by_cases h : i.1 = j.1 <;> simp [bundle_apply,h]

lemma bundle_zero : bundle (fun _ : S => (0 : Matrix L L R)) = 0 := by
  classical
  ext; simp [bundle_apply]

lemma strand_zero (L : Type*) : strand L (0 : Matrix S S R) = 0 := by
  classical
  ext; simp [strand_apply]

lemma bundle_diag [DecidableEq S] [DecidableEq L] (f : S → L → R) :
    bundle (fun s => diagonal (f s)) = diagonal (fun i => f i.1 i.2) := by
  rw [bundle_comp,comp_diagonal_diagonal]

lemma strand_diag [DecidableEq S] [DecidableEq L] (d : S → R) :
    strand L (diagonal d) = diagonal (fun i => d i.1) := by
  ext ⟨i,v⟩ ⟨j,w⟩; by_cases h : v=w <;> simp [diagonal_apply,strand_apply,h]

end Base

section Algebra
variable [Semiring R] (A B : S → Matrix L L R)

lemma bundle_one [DecidableEq S] [DecidableEq L] :
    bundle (fun _ : S => (1 : Matrix L L R)) = 1 :=
  bundle_diag (fun _ _ => 1)

lemma strand_one (L : Type*) [DecidableEq S] [DecidableEq L] :
    strand L (1 : Matrix S S R) = 1 :=
  strand_diag (fun _ => 1)

lemma bundle_add : bundle (fun s => A s + B s) = bundle A + bundle B := by
  classical
  ext i j; by_cases h : i.1 = j.1 <;> simp [bundle_apply,h]

lemma strand_add (L : Type*) (P Q : Matrix S S R) :
    strand L (P+Q) = strand L P + strand L Q := by
  classical
  ext i j; by_cases h : i.2 = j.2 <;> simp [strand_apply,h]

lemma strand_comp (L : Type*) [DecidableEq L] [Fintype L] (P : Matrix S S R) :
    strand L P = Matrix.comp _ _ _ _ _ (P.map (Matrix.scalar L)) := by
  ext i j; simp [strand_apply,scalar_apply,diagonal_apply]

variable [Fintype S]

lemma comp_mul [Fintype L] (P Q : Matrix S S (Matrix L L R)) :
    Matrix.comp _ _ _ _ _ (P*Q) =
      Matrix.comp _ _ _ _ _ P * Matrix.comp _ _ _ _ _ Q := by
  classical
  exact _root_.map_mul (Matrix.compRingEquiv S L R) P Q

lemma strand_mul (L : Type*) [Fintype L] (P Q : Matrix S S R) :
    strand L (P*Q) = strand L P * strand L Q := by
  classical
  rw [strand_comp,strand_comp,strand_comp, Matrix.map_mul, comp_mul]

variable [Fintype L]

lemma bundle_mul : bundle (fun s => A s * B s) = bundle A * bundle B := by
  classical
  rw [bundle_comp,bundle_comp,bundle_comp, ← comp_mul,diagonal_mul_diagonal]

lemma strand_mul_bundle (P : Matrix S S R) (i j : S × L) :
    (strand L P * bundle A) i j = P i.1 j.1 * A j.1 i.2 j.2 := by
  classical
  rw [strand_comp,bundle_comp, ← comp_mul, comp_apply, mul_diagonal, Matrix.map_apply,
    scalar_apply,diagonal_mul]

lemma bundle_mul_strand (P : Matrix S S R) (i j : S × L) :
    (bundle A * strand L P) i j = A i.1 i.2 j.2 * P i.1 j.1 := by
  classical
  rw [strand_comp,bundle_comp, ← comp_mul, comp_apply, diagonal_mul, Matrix.map_apply,
    scalar_apply,mul_diagonal]

end Algebra

lemma strand_slide [CommSemiring R] [Fintype S] [Fintype L]
    (P : Matrix S S R) (A B : S → Matrix L L R)
    (h : ∀ i j, P i j ≠ 0 → A j = B i) :
    strand L P * bundle A = bundle B * strand L P := by
  ext i j; rw [strand_mul_bundle,bundle_mul_strand]
  by_cases e : P i.1 j.1 = 0
  · rw [e,zero_mul,mul_zero]
  · rw [h i.1 j.1 e, mul_comm]

section Height
open Square

variable {K : Type*} [Field K]

lemma integral_strand (L : Type*) {P : Matrix S S K} (h : Integral P) :
    Integral (strand L P) := by
  classical
  intro i j; rw [strand_apply]; split
  · exact h _ _
  · exact isIntegral_zero

lemma integral_bundle {A : S → Matrix L L K} (h : ∀ s, Integral (A s)) :
    Integral (bundle A) := by
  classical
  intro i j; rw [bundle_apply]; split
  · exact h _ _ _
  · exact isIntegral_zero

lemma rowHt_strand (L : Type*) [NumberField K] [Finite S] [Finite L]
    (P : Matrix S S K) :
    rowHt (strand L P) ≤ rowHt P := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite L
  refine rowHt_le.mpr ⟨rowHt_nonneg _, fun σ i => ?_⟩
  simpa [Fintype.sum_prod_type,strand_apply, apply_ite] using le_rowHt P σ i.1

lemma rowHt_bundle [NumberField K] [Finite S] [Finite L]
    {A : S → Matrix L L K} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ s, rowHt (A s) ≤ r) :
    rowHt (bundle A) ≤ r := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite L
  refine rowHt_le.mpr ⟨hr, fun σ i => ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa [bundle_apply, apply_ite] using (rowHt_le.mp (h i.1)).2 σ i.2

end Height
end OAI.NumberTheory.RankCircuits.Pas
