module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Shelf: simultaneous direct sums in a specified set of columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

structure Shelf (ι : Type) (n : ℕ) (E B : Type) where
  col : B × E × Fin n ↪ ι

namespace Shelf

open Matrix

variable {ι : Type} {n : ℕ} {E B R R' : Type} [DecidableEq ι]
  [CommRing R] [CommRing R'] (s : Shelf ι n E B)

/-- Columns for a single block. -/
def strip (b : B) (e : E) : Fin n ↪ ι :=
  ⟨fun i ↦ s.col (b,e,i), fun _ _ h => (Prod.mk.inj (Prod.mk.inj
    (s.col.injective h)).2).2⟩

def matrix (x : B → MatFamily n E R) : Matrix ι ι R :=
  .of (Function.extend s.col
    (fun (b,e,i) ↦ Function.extend (s.strip b e) (x b e i) (fun _ ↦ 0))
    (1 : Matrix ι ι R))

section
variable (x : B → MatFamily n E R)

lemma matrix_row {i} (hi : i ∉ Set.range s.col) (j) :
    s.matrix x i j = if i = j then 1 else 0 := by
  erw [matrix, of_apply, Function.extend_apply' _ _ _ hi, one_apply]

lemma matrix_diag (b e i j) :
    s.matrix x (s.strip b e i) (s.strip b e j) = x b e i j := by
  change s.matrix x (s.col _) _ = _
  erw [matrix, of_apply, s.col.injective.extend_apply]
  exact (s.strip b e).injective.extend_apply ..

lemma matrix_other {b e j} (hj : j ∉ Set.range (s.strip b e)) (i) :
    s.matrix x (s.strip b e i) j = 0 := by
  change s.matrix x (s.col _) _ = _
  erw [matrix, of_apply, s.col.injective.extend_apply]
  exact Function.extend_apply' _ _ _ hj

end

omit [DecidableEq ι] in
lemma entry_induction (P : ι → ι → Prop)
    (diag : ∀ b e i j, P (s.strip b e i) (s.strip b e j))
    (other : ∀ b e i j, j ∉ Set.range (s.strip b e) → P (s.strip b e i) j)
    (row : ∀ i j, i ∉ Set.range s.col → P i j)
    (i j) : P i j := by
  by_cases hi : i ∈ Set.range s.col
  · obtain ⟨⟨b,e,i⟩,rfl⟩ := hi
    by_cases hj : j ∈ Set.range (s.strip b e)
    · obtain ⟨_,rfl⟩ := hj; exact diag b e ..
    · exact other b e _ _ hj
  · exact row _ _ hi

variable [Fintype ι]

lemma matrix_mul_apply (x : B → MatFamily n E R) {α : Type*}
    (N : Matrix ι α R) (b e i j) :
    (s.matrix x * N) (s.strip b e i) j =
      ∑ k, x b e i k * N (s.strip b e k) j := by
  rw [mul_apply]
  exact (Fintype.sum_of_injective _ (s.strip b e).injective _ _
    (fun _ h ↦ by rw [s.matrix_other _ h, zero_mul])
    (fun k ↦ by rw [s.matrix_diag])).symm

def matrixHom : (B → MatFamily n E R) →* Matrix ι ι R where
  toFun := s.matrix
  map_one' := by
    ext i j
    induction i, j using s.entry_induction
    case diag =>
      simp [matrix_diag, one_apply]
    case other b e i j hj =>
      rw [matrix_other _ _ hj, one_apply, ite_eq_right (fun h ↦ hj ⟨_, h⟩)]
    case row hi =>
      rw [matrix_row _ _ hi, one_apply]
  map_mul' x y := by
    ext i j
    induction i, j using s.entry_induction
    case diag =>
      rw [matrix_mul_apply]
      simp [matrix_diag, Matrix.mul_apply]
    case other hj =>
      simp [matrix_other _ _ hj, matrix_mul_apply]
    case row hi =>
      simp [Matrix.mul_apply, matrix_row _ _ hi]

def fill : (B → Gauge n E R) →* GL ι R :=
  (s.matrixHom.comp (MonoidHom.pi fun b ↦ Gauge.matrix.comp (Pi.evalMonoidHom _ b))).toHomUnits

variable (x : B → Gauge n E R)

lemma fill_val : (s.fill x).val = s.matrix (fun b ↦ Gauge.matrix (x b)) := rfl

lemma fill_diag (b e i j) :
    (s.fill x).val (s.strip b e i) (s.strip b e j) = (x b e).val i j :=
  s.matrix_diag ..

lemma fill_other {b e j} (hj : j ∉ Set.range (s.strip b e)) (i) :
    (s.fill x).val (s.strip b e i) j = 0 :=
  s.matrix_other _ hj i

lemma fill_row {i} (hi : i ∉ Set.range s.col) (j) :
    (s.fill x).val i j = if i = j then 1 else 0 :=
  s.matrix_row _ hi j

lemma fill_other' {b e i} (hi : i ∉ Set.range (s.strip b e)) (j) :
    (s.fill x).val i (s.strip b e j) = 0 := by
  by_cases h : i ∈ Set.range s.col
  · obtain ⟨⟨c,d,i⟩,rfl⟩ := h
    refine s.fill_other (b := c) (e := d) _ ?_ _
    rintro ⟨k,h⟩
    have hh : (c,d,k) = (b,e,j) := s.col.injective h
    cases hh
    exact hi ⟨_, rfl⟩
  · rw [s.fill_row _ h, ite_eq_right (fun he ↦ hi ⟨_, he.symm⟩)]

lemma fill_col {j} (hj : j ∉ Set.range s.col) (i) :
    (s.fill x).val i j = if i = j then 1 else 0 := by
  by_cases h : i ∈ Set.range s.col
  · obtain ⟨⟨b,e,i⟩,rfl⟩ := h
    rw [ite_eq_right (fun he ↦ hj ⟨_, he⟩)]
    apply s.fill_other
    rintro ⟨_,rfl⟩
    exact hj ⟨_, rfl⟩
  · exact s.fill_row _ h _

lemma map_fill (f : R →+* R') :
    GeneralLinearGroup.map f (s.fill x) = s.fill (fun b ↦ Gauge.map f (x b)) := by
  ext i j
  rw [GeneralLinearGroup.map_apply]
  induction i,j using s.entry_induction
  case diag => rw [fill_diag, fill_diag]; rfl
  case other hj => rw [fill_other _ _ hj, fill_other _ _ hj, map_zero]
  case row hi => simp [fill_row _ _ hi]

/-- A single block. -/
def one (n : ℕ) : Shelf (Fin n) n Unit Unit where
  col := ⟨fun x ↦ x.2.2, by intro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl⟩

lemma one_fill (x : Unit → Gauge n Unit R) :
    (one n).fill x = x () () := by
  ext i j
  exact (one n).fill_diag _ _ _ i j

end Shelf
end OAI.NumberTheory.Langlands.LatticeModifications
