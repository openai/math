module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Integral and diagonal GL in arbitrary rank index type
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Diagonal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Diagonal in the general linear group. Same definition as `MGL.diag`. -/
def gdiag : (ι → Rˣ) →* GL ι R :=
  MonoidHom.toHomUnits {
    toFun a := Matrix.diagonal fun i => (a i).val
    map_one' := Matrix.diagonal_one
    map_mul' _ _ := (Matrix.diagonal_mul_diagonal _ _).symm
  }

lemma val_gdiag (a : ι → Rˣ) :
    (gdiag a).val = Matrix.diagonal fun i => (a i).val := rfl

lemma gdiag_mul (a : ι → Rˣ) (g : GL ι R) (i j : ι) :
    (gdiag a * g) i j = (a i).val * g i j :=
  Matrix.diagonal_mul _ _ _ _

lemma mul_gdiag (g : GL ι R) (a : ι → Rˣ) (i j : ι) :
    (g * gdiag a) i j = g i j * (a j).val :=
  Matrix.mul_diagonal _ _ _ _

lemma map_gdiag (f : R →+* S) (a : ι → Rˣ) :
    Matrix.GeneralLinearGroup.map f (gdiag a) = gdiag fun i => Units.map f (a i) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, val_gdiag, val_gdiag]
  by_cases h : i = j <;> simp [h]

end Diagonal

variable {K L : Type*} [NormedField K] [NormedField L]

/-- Integral entries. -/
def Whole (g : GL ι K) : Prop := ∀ i j, ‖g i j‖ ≤ 1

/-- Same span lattice on columns. -/
def Same (g h : GL ι K) : Prop := Whole (g⁻¹ * h) ∧ Whole (h⁻¹ * g)

lemma Whole.one : Whole (1 : GL ι K) := by
  intro i j
  simpa only [Units.val_one, Matrix.one_apply] using (show ‖(if i = j then (1 : K) else 0)‖ ≤ 1 from by
    split <;> simp)

lemma whole_map (f : K →+* L) (hf : ∀ x, ‖f x‖ = ‖x‖) (g : GL ι K) :
    Whole (Matrix.GeneralLinearGroup.map f g) ↔ Whole g := by
  simp only [Whole, Matrix.GeneralLinearGroup.map_apply, hf]

lemma same_map (f : K →+* L) (hf : ∀ x, ‖f x‖ = ‖x‖) (g h : GL ι K) :
    Same (Matrix.GeneralLinearGroup.map f g) (Matrix.GeneralLinearGroup.map f h) ↔ Same g h := by
  simp only [Same, ← map_inv, ← map_mul, whole_map f hf]

lemma whole_gdiag {a : ι → Kˣ} :
    Whole (gdiag a) ↔ ∀ i, ‖(a i).val‖ ≤ 1 := by
  constructor
  · intro h i
    simpa [val_gdiag] using h i i
  · intro h i j
    by_cases hij : i = j <;> simp [val_gdiag, hij, h]

@[refl] lemma Same.refl (g : GL ι K) : Same g g := by simpa [Same] using (Whole.one (K := K) (ι := ι))

@[symm] lemma Same.symm {g h : GL ι K} (e : Same g h) : Same h g := And.symm e

lemma same_mul_left (k g h : GL ι K) : Same (k*g) (k*h) ↔ Same g h := by simp [Same, mul_assoc]

lemma Same.mul_left {g h : GL ι K} (e : Same g h) (k : GL ι K) : Same (k*g) (k*h) :=
  (same_mul_left ..).mpr e

variable [IsUltrametricDist K]

lemma Whole.mul {g h : GL ι K} (e : Whole g) (e' : Whole h) : Whole (g * h) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun k _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (e _ _)).trans (e' _ _)

@[trans] lemma Same.trans {g h k : GL ι K} (e : Same g h) (e' : Same h k) : Same g k :=
  ⟨by simpa [mul_assoc] using e.left.mul e'.left, by simpa [mul_assoc] using e'.right.mul e.right⟩

instance : Trans (@Same ι _ _ K _) (@Same ι _ _ K _) (@Same ι _ _ K _) where
  trans := Same.trans

end OAI.NumberTheory.Langlands.LatticeModifications
