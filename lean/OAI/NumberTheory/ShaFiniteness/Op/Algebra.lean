module
public import OAI.NumberTheory.ShaFiniteness.Op.Basic

/-! # Operator algebra -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

@[simp] theorem coeff_zero (i j : S) (g : Hy G) :
    (0 : Op S K G).coeff i j g = 0 := by standardize; rfl
@[simp] theorem coeff_add (A B : Op S K G) (i j : S) (g : Hy G) :
    (A+B).coeff i j g = A.coeff i j g + B.coeff i j g := by standardize; rfl

@[simp] theorem coeff_neg (A : Op S K G) (i j : S) (g : Hy G) :
    (-A).coeff i j g = -A.coeff i j g := by standardize; rfl
@[simp] theorem coeff_sub (A B : Op S K G) (i j : S) (g : Hy G) :
    (A-B).coeff i j g = A.coeff i j g - B.coeff i j g := by standardize; rfl
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Op S K G) (i j : S) (g : Hy G) :
    (∑ a ∈ s, f a).coeff i j g = ∑ a ∈ s, (f a).coeff i j g := by
  classical
  induction s using Finset.induction_on <;> simp_all

open Classical

theorem coeff_scalar (x : Hy K) (i j : S) (g : Hy G) :
    (scalar x).coeff i j g = if i = j ∧ 1 = g then x else 0 := by
  split_ifs with h <;> standardize with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all

@[simp] theorem coeff_scalar_mul (x : Hy K) (A : Op S K G) (i j : S) (g : Hy G) :
    (scalar x * A).coeff i j g = x * A.coeff i j g := by
  standardize
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul]

@[simp] theorem coeff_mul_scalar (x : Hy K) (A : Op S K G) (i j : S) (g : Hy G) :
    (A * scalar x).coeff i j g = A.coeff i j g * x := by
  standardize
  rw [Matrix.mul_diagonal, MonoidAlgebra.coeff_mul_single_one]

theorem scalar_commute (x : Hy K) (A : Op S K G) : Commute (scalar x) A :=
  ext fun _ _ _ => by simp [mul_comm]

@[simp] theorem scalar_zero : scalar (0 : Hy K) = (0 : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_scalar]

@[simp] theorem scalar_one : scalar (1 : Hy K) = (1 : Op S K G) := by standardize; rfl

theorem scalar_add (x y : Hy K) : scalar (x+y) = (scalar x + scalar y : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_scalar, ite_add_ite]

theorem scalar_mul (x y : Hy K) : scalar (x*y) = (scalar x * scalar y : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_scalar]

def scalarHom : Hy K →+* Op S K G where
  toFun := scalar
  map_zero' := scalar_zero
  map_one' := scalar_one
  map_add' := scalar_add
  map_mul' := scalar_mul

theorem scalar_neg (x : Hy K) : scalar (-x) = (-scalar x : Op S K G) := map_neg scalarHom x

theorem scalar_sub (x y : Hy K) : scalar (x-y) = (scalar x - scalar y : Op S K G) :=
  map_sub scalarHom x y

theorem scalar_injective [Nonempty S] : Function.Injective (scalar : Hy K → Op S K G) := by
  inhabit S.El
  intro x y h
  simpa [coeff_scalar] using congrArg (fun A => A.coeff default default 1) h

theorem scalar_ne_zero [Nonempty S] {x : Hy K} (hx : x ≠ 0) :
    (scalar x : Op S K G) ≠ 0 := by rw [←scalar_zero]; exact fun h => hx (scalar_injective h)

instance [Nonempty S] : Nontrivial (Op S K G) :=
  ⟨_, _, scalar_ne_zero one_ne_zero⟩

theorem coeff_one (i j : S) (g : Hy G) :
    (1 : Op S K G).coeff i j g = if i = j ∧ 1 = g then 1 else 0 := by
  rw [←scalar_one, coeff_scalar]

@[simp] theorem scalar_scalar (x : Hy K) : (scalar x : Op S K G).Scalar := ⟨_, rfl⟩

theorem Scalar.commute (h : A.Scalar) (B : Op S K G) : Commute A B := by
  obtain ⟨_, rfl⟩ := h; exact scalar_commute ..

@[simp] theorem scalar_zero' : (0 : Op S K G).Scalar := ⟨_, scalar_zero.symm⟩
@[simp] theorem scalar_one' : (1 : Op S K G).Scalar := ⟨_, scalar_one.symm⟩

theorem Scalar.add (h : A.Scalar) (k : B.Scalar) : (A+B).Scalar := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := k
  exact ⟨_, (scalar_add ..).symm⟩

theorem Scalar.sub (h : A.Scalar) (k : B.Scalar) : (A-B).Scalar := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := k
  exact ⟨_, (scalar_sub ..).symm⟩

theorem Scalar.mul (h : A.Scalar) (k : B.Scalar) : (A*B).Scalar := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := k
  exact ⟨_, (scalar_mul ..).symm⟩

theorem Scalar.neg (h : A.Scalar) : (-A).Scalar := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨_, (scalar_neg ..).symm⟩

theorem coeff_gate (g : G) (i j : S) (h : Hy G) :
    (gate g : Op S K G).coeff i j h = if i = j ∧ ★(g) = h then 1 else 0 := by
  split_ifs with e <;> standardize with e
  · rcases e with ⟨rfl, rfl⟩; simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all

theorem coeff_gate_mul (g : G) (A : Op S K G) (i j : S) (h : Hy G) :
    (gate g * A).coeff i j h = A.coeff i j ((★(g) : Hy G)⁻¹ * h) := by
  standardize
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_mul_apply, one_mul]

theorem coeff_mul_gate (g : G) (A : Op S K G) (i j : S) (h : Hy G) :
    (A * gate g).coeff i j h = A.coeff i j (h * (★(g) : Hy G)⁻¹) := by
  standardize
  rw [Matrix.mul_diagonal, MonoidAlgebra.coeff_mul_single_apply, mul_one]

@[simp] theorem gate_one : gate (1 : G) = (1 : Op S K G) := by standardize; rfl

theorem gate_mul (g h : G) : gate (g*h) = (gate g * gate h : Op S K G) := by
  standardize
  simp [Matrix.diagonal_mul_diagonal, MonoidAlgebra.single_mul_single]

theorem coeff_mask_mul (f : IPred S) (A : Op S K G) (i j : S) (g : Hy G) :
    (mask f * A).coeff i j g = if i ∈ f then A.coeff i j g else 0 := by
  split_ifs with h <;> standardize with h <;> simp [Matrix.diagonal_mul, h]

theorem coeff_mul_mask (A : Op S K G) (f : IPred S) (i j : S) (g : Hy G) :
    (A * mask f).coeff i j g = if j ∈ f then A.coeff i j g else 0 := by
  split_ifs with h <;> standardize with h <;> simp [Matrix.mul_diagonal, h]

theorem coeff_mask (f : IPred S) (i j : S) (g : Hy G) :
    (mask f : Op S K G).coeff i j g = if i = j ∧ 1 = g ∧ i ∈ f then 1 else 0 := by
  rw [← mul_one (mask f), coeff_mask_mul, coeff_one]
  by_cases h : i ∈ f <;> simp [h]

theorem mask_true : mask (S := S) ★(fun _ : S => True) = (1 : Op S K G) := by
  standardize
  simp

theorem mask_false : mask (S := S) ★(fun _ : S => False) = (0 : Op S K G) := by
  standardize
  simp

theorem mask_mul (f g : IPred S) :
    mask f * mask g = (mask ★(fun i => f i ∧ g i) : Op S K G) := by
  standardize
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; by_cases h : f i <;> simp [h]

@[simp] theorem mask_idem (f : IPred S) :
    mask f * mask f = (mask f : Op S K G) := by
  rw [mask_mul]; congr 1; standardize; simp

theorem mask_commute (f g : IPred S) :
    Commute (mask f) (mask g : Op S K G) := by
  show _ * _ = _ * _
  rw [mask_mul, mask_mul]
  congr 1; standardize; simp [and_comm]

theorem coeff_ofMatrix (M : HMatrix S S K) (i j : S) (g : Hy G) :
    (ofMatrix M).coeff i j g = if 1 = g then M i j else 0 := by
  split_ifs with h <;> standardize with h <;> simp [h]

@[simp] theorem ofMatrix_zero : ofMatrix (0 : HMatrix S S K) = (0 : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_ofMatrix]

@[simp] theorem ofMatrix_one : ofMatrix (1 : HMatrix S S K) = (1 : Op S K G) := by
  standardize
  apply Matrix.ext; intro i j; by_cases h : i = j
  · subst j; simp [MonoidAlgebra.one_def]
  · simp [h]

theorem ofMatrix_add (M N : HMatrix S S K) :
    ofMatrix (M+N) = (ofMatrix M + ofMatrix N : Op S K G) :=
  ext fun _ _ _ => by simp [coeff_ofMatrix, ite_add_ite]

theorem ofMatrix_mul (M N : HMatrix S S K) :
    ofMatrix (M*N) = (ofMatrix M * ofMatrix N : Op S K G) := by
  standardize
  exact Matrix.map_mul (f := MonoidAlgebra.singleOneRingHom)

theorem ofMatrix_commute (M : HMatrix S S K) (g : G) :
    Commute (ofMatrix M) (gate g) := by
  show _ * _ = _ * _
  standardize
  apply Matrix.ext; intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact MonoidAlgebra.single_one_comm ..

theorem matrix_apply (A : Op S K G) (i j : S) : A.matrix i j = A.coeff i j 1 := by
  standardize; rfl

@[simp] theorem matrix_ofMatrix (M : HMatrix S S K) : (ofMatrix (G := G) M).matrix = M :=
  HMatrix.ext fun _ _ => by simp [matrix_apply, coeff_ofMatrix]

end OAI.NumberTheory.ShaFiniteness.Op
