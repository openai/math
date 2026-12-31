module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia

/-!
# Changing the horizontal term of an Euler polynomial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Regalia

variable {ι : Type} (B : Regalia ι) (g : MvPolynomial ι ℚ)
open MvPolynomial

/-- Change constant (relative to cost) while keeping other terms fixed. -/
def retune : Regalia ι :=
  ⟨B.poly - rename some (B.normal X 0) + rename some g⟩

lemma horizontal_homog {m} (h : B.Homog m) :
    (B.normal (X (R := ℚ)) 0).IsHomogeneous m :=
  h.homogeneous_normal X (isHomogeneous_X ℚ) 0 (isHomogeneous_zero ..)

lemma retune_homog {m} (h : B.Homog m) (hg : g.IsHomogeneous m) :
    (B.retune g).Homog m := by
  exact (h.sub (B.horizontal_homog h).rename_isHomogeneous).add hg.rename_isHomogeneous

lemma retune_normal {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) (d : A) :
    (B.retune g).normal x d = B.normal x d - aeval x (B.normal (X (R := ℚ)) 0) + aeval x g := by
  unfold retune normal
  rw [map_add,map_sub,aeval_rename,aeval_rename]
  rfl

lemma retune_horizontal : (B.retune g).normal X 0 = g := by
  simp [retune_normal,aeval_X_left]

lemma retune_monic {m} (h : B.Homog m) (hg : g.IsHomogeneous m) (pos : 0 < m)
    (h' : B.Monic m) : (B.retune g).Monic m := by
  have hz (p : MvPolynomial ι ℚ) (hp : p.IsHomogeneous m) :
      aeval (0 : ι → MvPolynomial Unit ℚ) p = 0 := by
    have he : constantCoeff p = 0 := by
      by_contra e
      exact pos.ne (by simpa using hp (show p.coeff 0 ≠ 0 from e))
    rw [aeval_zero,he,map_zero]
  unfold Monic
  rw [retune_normal,hz g hg,hz _ (B.horizontal_homog h),add_zero,sub_zero]
  exact h'

end OAI.NumberTheory.Langlands.LatticeModifications.Regalia
