module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Band
public import OAI.NumberTheory.RankCircuits.Pas.Block.Bundle

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.Prism

open Pas Matrix
variable {S L : Type*} [Fintype S] [Fintype L] [DecidableEq S] [DecidableEq L]

variable {A : Type*} [CommRing A]

lemma sandwich (X Y : Matrix S S A) (d : S × L → A) (i j : S × L) :
    (strand L X * diagonal d * strand L Y) i j =
      if i.2 = j.2 then
        (X * diagonal (fun s => d (s,i.2)) * Y) i.1 j.1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [mul_diagonal, strand_apply]
  by_cases h : i.2 = j.2 <;> simp [h]

def stencil (c : S → Bool) : Matrix S S ℤ :=
  diagonal (fun i => if c i then 1 else 0)

omit [Fintype S] in
lemma stencil_cast (c : S → Bool) :
    icast A (stencil c) = diagonal (fun i => if c i then 1 else 0) := by
  ext i j; simp [icast_apply, stencil, diagonal_apply]


omit [Fintype L] [Fintype S] [DecidableEq S] [DecidableEq L] in
private lemma cast_strand (Z : Matrix S S ℤ) :
    icast A (strand L Z) = strand L (icast A Z) :=
  (strand_map L Z (fun x => (x:A)) (by simp)).symm

lemma Rail.strand_ideal {m : ℕ} (R : Rail S m) {k} (hk : R.Fits k)
    {power} (ha : R.Affine power) {h : ℕ} (left right : S → Bool)
    (apart : ∀ i j, left i → right j → h ≤ (R.index i).val - (R.index j).val)
    (I : Ideal A) (u : L → Aˣ) (hu : ∀ l, (u l - 1 : A) ∈ I)
    (i j : S × L) :
    (icast A (strand L (stencil left * R.decode k)) *
      diagonal (fun v : S × L => ((u v.2 ^ power v.1 : Aˣ) : A)) *
      icast A (strand L (R.encode * stencil right))) i j ∈ I ^ h := by
  rw [cast_strand, cast_strand, sandwich]
  split
  · rw [icast_mul, stencil_cast, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul,
      icast_mul, stencil_cast]
    simp only [← Matrix.mul_assoc, mul_diagonal]
    split
    · rename_i a
      split
      · rename_i b
        rw [one_mul, mul_one]
        exact Ideal.pow_le_pow_right (apart _ _ a b)
          (R.conjugate_ideal hk ha I _ (hu i.2) _ _)
      · simp
    · simp
  · exact Ideal.zero_mem _

end OAI.NumberTheory.RankCircuits.Prism
