module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.RepeatAPI

/-!
# Block matrix algebra
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

/-- Rectangle filled over A. -/
def Over (A : StarSubalgebra ℝ (Mat n)) (X : Rect n ι κ) : Prop := ∀ i j, X i j ∈ A

def Column (A : StarSubalgebra ℝ (Mat n)) (x : ι → Mat n) : Prop := ∀ i, x i ∈ A

variable {D E : Sq n ι} {X Y : Rect n ι κ} {x y : ι → Mat n}

namespace Over

lemma zero : Over A (0 : Rect n ι κ) := fun _ _ => A.zero_mem
lemma one [DecidableEq ι] : Over A (1 : Sq n ι) := by
  intro i j; rw [one_apply]; split
  · exact A.one_mem
  · exact A.zero_mem

lemma add (h : Over A X) (h' : Over A Y) : Over A (X+Y) :=
  fun _ _ => A.add_mem (h _ _) (h' _ _)

lemma sub (h : Over A X) (h' : Over A Y) : Over A (X-Y) :=
  fun _ _ => A.sub_mem (h _ _) (h' _ _)

lemma smul (h : Over A X) (r : ℝ) : Over A (r • X) :=
  fun _ _ => A.toSubmodule.smul_mem r (h _ _)

lemma mul [Fintype κ] (h : Over A X) {Z : Rect n κ τ} (h' : Over A Z) : Over A (X*Z) :=
  fun _ _ => A.sum_mem fun _ _ => A.mul_mem (h _ _) (h' _ _)

lemma conjTranspose (h : Over A X) : Over A Xᴴ :=
  fun _ _ => star_mem (h _ _)

lemma column (h : Over A X) (j : κ) : Column A (fun i => X i j) := fun i => h i j

end Over

lemma Column.zero : Column A (0 : ι → Mat n) := fun _ => A.zero_mem

lemma Column.smul (h : Column A x) (r : ℝ) : Column A (r • x) :=
  fun _ => A.toSubmodule.smul_mem r (h _)

lemma Column.col (h : Column A x) : Over A (col x) := fun _ _ => h _

namespace Herm

lemma over (h : Herm A D) : Over A D := h.2

lemma zero : Herm A (0 : Sq n ι) := ⟨isHermitian_zero, Over.zero⟩
lemma one [DecidableEq ι] : Herm A (1 : Sq n ι) := ⟨isHermitian_one, Over.one⟩

lemma add (h : Herm A D) (h' : Herm A E) : Herm A (D+E) :=
  ⟨h.1.add h'.1, h.over.add h'.over⟩

lemma sub (h : Herm A D) (h' : Herm A E) : Herm A (D-E) :=
  ⟨h.1.sub h'.1, h.over.sub h'.over⟩

lemma smul (h : Herm A D) (r : ℝ) : Herm A (r • D) :=
  ⟨h.1.smul (by rfl), h.over.smul _⟩

lemma submatrix (h : Herm A D) (f : κ → ι) : Herm A (D.submatrix f f) :=
  ⟨h.1.submatrix _, fun _ _ => h.2 _ _⟩

lemma delete (h : Herm A D) (i) : Herm A (delete D i) := h.submatrix _

lemma attach (h : Herm A D) (hX : Over A X) {F : Sq n κ} (h' : Herm A F) :
    Herm A (attach D X F) := by
  constructor
  · unfold MatrixVolume.attach IsHermitian
    rw [fromBlocks_conjTranspose, h.1.eq, h'.1.eq, conjTranspose_conjTranspose]
  · rintro (i|i) (j|j)
    · exact h.2 _ _
    · exact hX _ _
    · exact hX.conjTranspose _ _
    · exact h'.2 _ _

lemma augment (h : Herm A D) (hx : Column A x) (a t : ℝ) : Herm A (augment a D x t) := by
  apply h.attach hx.col
  constructor
  · ext i j : 1
    simp [diagVal]
  · exact fun _ _ => A.toSubmodule.smul_mem _ A.one_mem

lemma bump (h : Herm A D) (a : ℝ) (i : ι) (s : ℝ) : Herm A (bump a D i s) := by
  classical
  apply h.add
  constructor
  · simp [IsHermitian, diagVal]
  · intro j k
    rw [single, of_apply]; split
    · exact A.toSubmodule.smul_mem _ A.one_mem
    · exact A.zero_mem

lemma sandwich [Fintype ι] (h : Herm A D) {Z : Rect n κ ι} (hZ : Over A Z) :
    Herm A (Z * D * Zᴴ) := by
  refine ⟨?_, (hZ.mul h.over).mul hZ.conjTranspose⟩
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    h.1.eq, Matrix.mul_assoc]

end Herm

lemma sqr_eq (x : ι → Mat n) : sqr x = col x * (col x)ᴴ := by
  ext i j : 1
  simp [sqr, col, mul_apply]

lemma Column.sqr (h : Column A x) : Herm A (sqr x) := by
  rw [sqr_eq]
  exact ⟨by simp [IsHermitian], h.col.mul h.col.conjTranspose⟩

lemma sqr_smul (r : ℝ) (x : ι → Mat n) : sqr (r • x) = r^2 • sqr x := by
  ext i j : 1
  simp [sqr, sq, smul_smul]

@[simp] lemma sqr_zero : sqr (0 : ι → Mat n) = 0 := by
  ext i j : 1
  simp [sqr]

/-- The space of Hermitian matrices over A. -/
def space (A : StarSubalgebra ℝ (Mat n)) (ι : Type) : Submodule ℝ (Sq n ι) where
  carrier := {D | Herm A D}
  zero_mem' := Herm.zero
  add_mem' := Herm.add
  smul_mem' r _ h := Herm.smul h r

lemma herm (d : space A ι) : Herm A d.val := d.property

def Herm.vec (h : Herm A D) : space A ι := ⟨D,h⟩

@[simp] lemma Herm.coe_vec (h : Herm A D) : (h.vec : Sq n ι) = D := rfl

lemma isClosed_herm [Fintype ι] : IsClosed {D : Sq n ι | Herm A D} :=
  (space A ι).closed_of_finiteDimensional

lemma herm_sum (s : Finset τ) (d : τ → Sq n ι) (hd : ∀ i ∈ s, Herm A (d i)) :
    Herm A (∑ i ∈ s, d i) :=
  (space A ι).sum_mem hd

@[simp] lemma theta_zero : theta (0 : Mat n) = 0 := by simp [theta]

@[simp] lemma theta_add (x y : Mat n) : theta (x+y) = theta x + theta y := by
  simp [theta, add_div]

@[simp] lemma theta_sub (x y : Mat n) : theta (x-y) = theta x - theta y := by
  simp [theta, sub_div]

@[simp] lemma theta_smul (r : ℝ) (x : Mat n) : theta (r • x) = r * theta x := by
  simp [theta, mul_div_assoc]

lemma theta_one (hn : 0 < n) : theta (1 : Mat n) = 1 := by
  simp [theta, hn.ne']

lemma width_diag (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) (t) :
    a * theta (diagVal a t : Mat n) = t := by
  simp [diagVal, theta_one hn]
  field_simp

lemma Same.add {D' E' : Sq n ι} (h : Same D E) (h' : Same D' E') :
    Same (D+D') (E+E') := by
  constructor
  · intro; simp [h.1,h'.1]
  · intro i j hij; rw [Matrix.add_apply, Matrix.add_apply, h.2 i j hij, h'.2 i j hij]

lemma Same.smul (h : Same D E) (r : ℝ) : Same (r • D) (r • E) := by
  constructor
  · intro; simp [h.1]
  · intro i j hij; rw [Matrix.smul_apply, Matrix.smul_apply, h.2 i j hij]

lemma Same.refl (D : Sq n ι) : Same D D := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

section Flat

variable {W : Rect n κ τ}

lemma flat_mul [Fintype κ] (X : Rect n ι κ) (W : Rect n κ τ) :
    flat (X * W) = flat X * flat W := by
  ext ⟨i,i'⟩ ⟨j,j'⟩
  change (∑ k, X i k * W k j) i' j' = _
  simp only [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]
  rfl

lemma flat_one [DecidableEq ι] : flat (1 : Sq n ι) = 1 := by
  ext ⟨i,i'⟩ ⟨j,j'⟩
  change (1 : Sq n ι) i j i' j' = _
  by_cases h : i = j <;> simp [one_apply, h]

lemma flat_conjTranspose (X : Rect n ι κ) : flat Xᴴ = (flat X)ᴴ := rfl

lemma flat_zero : flat (0 : Rect n ι κ) = 0 := rfl
lemma flat_add (X Y : Rect n ι κ) : flat (X+Y) = flat X + flat Y := rfl
lemma flat_sub (X Y : Rect n ι κ) : flat (X-Y) = flat X - flat Y := rfl
lemma flat_smul (r : ℝ) (X : Rect n ι κ) : flat (r • X) = r • flat X := rfl

def flatLinear : Rect n ι κ ≃ₗ[ℝ] Matrix (ι × Fin n) (κ × Fin n) ℂ where
  toEquiv := flat
  map_add' := flat_add
  map_smul' := flat_smul

lemma continuous_flat [Fintype ι] [Fintype κ] : Continuous (flat (n := n) (ι := ι) (κ := κ)) :=
  flatLinear.toContinuousLinearEquiv.continuous

lemma flat_hermitian : (flat D).IsHermitian ↔ D.IsHermitian := by
  rw [IsHermitian, IsHermitian, ← flat_conjTranspose, flat.injective.eq_iff]

end Flat

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
