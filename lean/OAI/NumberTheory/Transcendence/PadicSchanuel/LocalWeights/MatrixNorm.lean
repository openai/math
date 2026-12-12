module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Defs

/-!
# Maximum-entry norms over a nonarchimedean field

The maximum-entry norm is the operator norm for the vector sup norm.
It is submultiplicative and behaves multiplicatively under Kronecker
products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {I X Y Z W : Type}

section
variable {F : Type} [Field F] [UltrametricAbsoluteValue F]

lemma UltrametricAbsoluteValue.sum_le {ι : Type*} (s : Finset ι) {x : ι → F} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, ν (x i) ≤ b) :
    ν (∑ i ∈ s, x i) ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa using hb
  exact (ultrametric.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ h)

section
variable [Fintype X] [Fintype Y]

lemma vectorSupNorm_nonneg (x : X → F) : 0 ≤ vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_nonneg x

@[simp] lemma vectorSupNorm_zero : vectorSupNorm (0 : X → F) = 0 := by
  let : NormedField F := ν.toNormedField
  exact norm_zero (E := X → F)

lemma vectorSupNorm_pos {x : X → F} (hx : x ≠ 0) : 0 < vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_pos_iff.mpr hx

lemma vectorSupNorm_le {b : ℝ} (hb : 0 ≤ b) {x : X → F} (h : ∀ i, ν (x i) ≤ b) :
    vectorSupNorm x ≤ b := by
  let : NormedField F := ν.toNormedField
  exact (pi_norm_le_iff_of_nonneg hb).mpr h

lemma norm_le_vectorSupNorm (x : X → F) (i : X) : ν (x i) ≤ vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_le_pi_norm x i

lemma exists_norm_eq_vectorSupNorm [Nonempty X] (x : X → F) : ∃ i, vectorSupNorm x = ν (x i) := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ν (x i))
  exact ⟨i, le_antisymm (vectorSupNorm_le (ν.nonneg _) hi) (norm_le_vectorSupNorm ..)⟩

lemma vectorSupNorm_add_le_max : IsNonarchimedean (vectorSupNorm : (X → F) → ℝ) :=
  fun _ _ => vectorSupNorm_le (le_sup_of_le_left (vectorSupNorm_nonneg _)) fun _ =>
    (ultrametric ..).trans (sup_le_sup (norm_le_vectorSupNorm ..) (norm_le_vectorSupNorm ..))

lemma vectorSupNorm_add_le (x y : X → F) : vectorSupNorm (x + y) ≤ vectorSupNorm x + vectorSupNorm y := by
  let : NormedField F := ν.toNormedField
  exact norm_add_le x y

@[simp] lemma vectorSupNorm_neg (x : X → F) : vectorSupNorm (-x) = vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_neg x

lemma vectorSupNorm_smul (c : F) (x : X → F) : vectorSupNorm (c • x) = ν c * vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_smul c x

lemma vectorSupNorm_sum_le (s : Finset I) (x : I → X → F) :
    vectorSupNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, vectorSupNorm (x i) := by
  let : NormedField F := ν.toNormedField
  exact norm_sum_le s x

lemma vectorSupNorm_sum_le_of_le (s : Finset I) {x : I → X → F} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, vectorSupNorm (x i) ≤ b) :
    vectorSupNorm (∑ i ∈ s, x i) ≤ b := by
  apply vectorSupNorm_le hb
  intro j
  rw [Finset.sum_apply]
  exact UltrametricAbsoluteValue.sum_le _ hb (fun i hi => (norm_le_vectorSupNorm ..).trans (h i hi))

lemma vectorSupNorm_comp_le (x : X → F) (f : Y → X) : vectorSupNorm (x ∘ f) ≤ vectorSupNorm x :=
  vectorSupNorm_le (vectorSupNorm_nonneg _) (fun i => norm_le_vectorSupNorm x (f i))

lemma vectorSupNorm_comp_equiv (x : X → F) (e : Y ≃ X) : vectorSupNorm (x ∘ e) = vectorSupNorm x := by
  apply le_antisymm (vectorSupNorm_comp_le ..)
  simpa [Function.comp_assoc] using vectorSupNorm_comp_le (x ∘ e) e.symm

@[simp]
lemma vectorSupNorm_single [DecidableEq X] (i : X) (c : F) : vectorSupNorm (Pi.single i c : X → F) = ν c := by
  let : NormedField F := ν.toNormedField
  exact Pi.norm_single (G := fun _ => F) (i := i) c

lemma vectorSupNorm_tmul (x : X → F) (y : Y → F) :
    vectorSupNorm (tmul x y) = vectorSupNorm x * vectorSupNorm y := by
  apply le_antisymm
  · apply vectorSupNorm_le (mul_nonneg (vectorSupNorm_nonneg _) (vectorSupNorm_nonneg _))
    rintro ⟨i,j⟩
    rw [tmul_apply, map_mul]
    exact mul_le_mul (norm_le_vectorSupNorm ..) (norm_le_vectorSupNorm ..) (ν.nonneg _) (vectorSupNorm_nonneg _)
  rcases isEmpty_or_nonempty X with he|hne
  · rw [Subsingleton.elim x 0, vectorSupNorm_zero, zero_mul]
    exact vectorSupNorm_nonneg _
  rcases isEmpty_or_nonempty Y with he|hne'
  · rw [Subsingleton.elim y 0, vectorSupNorm_zero, mul_zero]
    exact vectorSupNorm_nonneg _
  obtain ⟨i,hi⟩ := exists_norm_eq_vectorSupNorm x
  obtain ⟨j,hj⟩ := exists_norm_eq_vectorSupNorm y
  rw [hi,hj, ← map_mul]
  exact norm_le_vectorSupNorm (tmul x y) (i,j)

lemma vectorSupNorm_tpi [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → F) : vectorSupNorm (tpi x) = ∏ i, vectorSupNorm (x i) := by
  apply le_antisymm
  · apply vectorSupNorm_le (Finset.prod_nonneg fun _ _ => vectorSupNorm_nonneg _)
    intro y
    rw [tpi_apply, map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => ν.nonneg _) (fun _ _ => norm_le_vectorSupNorm ..)
  by_cases h : ∃ i, IsEmpty (A i)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show vectorSupNorm (x i) = 0 by
      rw [Subsingleton.elim (x i) 0, vectorSupNorm_zero])]
    exact vectorSupNorm_nonneg _
  have : ∀ i, Nonempty (A i) := by simpa using h
  choose y hy using fun i => exists_norm_eq_vectorSupNorm (x i)
  simpa [hy] using norm_le_vectorSupNorm (tpi x) y

lemma vectorSupNorm_tpow (x : X → F) (n : ℕ) : vectorSupNorm (tpow x n) = vectorSupNorm x ^ n := by
  simp [tpow, vectorSupNorm_tpi]

lemma matrixMaxNorm_nonneg (M : Matrix X Y F) : 0 ≤ matrixMaxNorm M := vectorSupNorm_nonneg _

lemma norm_le_matrixMaxNorm (M : Matrix X Y F) (i : X) (j : Y) :
    ν (M i j) ≤ matrixMaxNorm M :=
  norm_le_vectorSupNorm (vec M) (i,j)

lemma entrywiseNormBound_iff (M : Matrix X Y F) (b : ℝ) : EntrywiseNormBound M b ↔ matrixMaxNorm M ≤ b :=
  ⟨fun h => vectorSupNorm_le h.1 fun _ => h.2 _ _,
   fun h => ⟨(matrixMaxNorm_nonneg _).trans h, fun i j => (norm_le_matrixMaxNorm M i j).trans h⟩⟩

lemma EntrywiseNormBound.norm (M : Matrix X Y F) : EntrywiseNormBound M (matrixMaxNorm M) := (entrywiseNormBound_iff ..).mpr le_rfl

end

open scoped Kronecker

namespace EntrywiseNormBound
variable {M : Matrix X Y F} {a b : ℝ}

lemma mono (h : EntrywiseNormBound M a) (hle : a ≤ b) : EntrywiseNormBound M b :=
  ⟨h.1.trans hle, fun i j => (h.2 i j).trans hle⟩

lemma submatrix (h : EntrywiseNormBound M a) (f : Z → X) (g : W → Y) :
    EntrywiseNormBound (M.submatrix f g) a := ⟨h.1, fun i j => h.2 (f i) (g j)⟩

lemma reindex (h : EntrywiseNormBound M a) (e : Z ≃ X) (f : W ≃ Y) :
    EntrywiseNormBound (M.submatrix e f) a := h.submatrix e f

lemma transpose (h : EntrywiseNormBound M a) : EntrywiseNormBound Mᵀ a :=
  ⟨h.1, fun i j => h.2 j i⟩

lemma zero : EntrywiseNormBound (0 : Matrix X Y F) 0 := by simp [EntrywiseNormBound]

lemma one [DecidableEq X] : EntrywiseNormBound (1 : Matrix X X F) 1 := by
  refine ⟨zero_le_one, fun i j => ?_⟩
  rw [Matrix.one_apply]; split <;> simp

lemma diagonal [DecidableEq X] (x : X → F) (hb : 0 ≤ b) (hx : ∀ i, ν (x i) ≤ b) :
    EntrywiseNormBound (Matrix.diagonal x) b := by
  refine ⟨hb, fun i j => ?_⟩
  by_cases h : i = j
  · simpa [h] using hx j
  · simpa [h] using hb

lemma col [Fintype X] (x : X → F) :
    EntrywiseNormBound (Matrix.of fun i (_ : Y) => x i) (vectorSupNorm x) :=
  ⟨vectorSupNorm_nonneg _, fun i _ => norm_le_vectorSupNorm x i⟩

lemma add_same {N : Matrix X Y F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N a) :
    EntrywiseNormBound (M + N) a :=
  ⟨h.1, fun i j => (ultrametric ..).trans (sup_le (h.2 i j) (g.2 i j))⟩

lemma add {N : Matrix X Y F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N b) :
    EntrywiseNormBound (M + N) (a+b) :=
  (h.mono (le_add_of_nonneg_right g.1)).add_same (g.mono (le_add_of_nonneg_left h.1))

lemma sum_same (s : Finset I) {M : I → Matrix X Y F} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, EntrywiseNormBound (M i) b) :
    EntrywiseNormBound (∑ i ∈ s, M i) b := by
  refine ⟨hb, fun i j => ?_⟩
  rw [Matrix.sum_apply]
  exact UltrametricAbsoluteValue.sum_le _ hb fun _ hi => (h _ hi).2 _ _

lemma sum (s : Finset I) {M : I → Matrix X Y F} {a : I → ℝ} (h : ∀ i ∈ s, EntrywiseNormBound (M i) (a i)) :
    EntrywiseNormBound (∑ i ∈ s, M i) (∑ i ∈ s, a i) :=
  sum_same _ (Finset.sum_nonneg fun _ hi => (h _ hi).1) fun _ hi =>
    (h _ hi).mono (Finset.single_le_sum (fun _ hj => (h _ hj).1) hi)

lemma neg (h : EntrywiseNormBound M a) : EntrywiseNormBound (-M) a :=
  ⟨h.1, fun i j => by simpa using h.2 i j⟩

lemma smul (h : EntrywiseNormBound M a) (c : F) : EntrywiseNormBound (c • M) (ν c * a) := by
  refine ⟨mul_nonneg (ν.nonneg _) h.1, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul_of_nonneg_left (h.2 i j) (ν.nonneg _)

lemma mul [Fintype Y] {N : Matrix Y Z F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N b) :
    EntrywiseNormBound (M * N) (a*b) := by
  refine ⟨mul_nonneg h.1 g.1, fun i j => ?_⟩
  rw [Matrix.mul_apply]
  refine UltrametricAbsoluteValue.sum_le _ (mul_nonneg h.1 g.1) fun k _ => ?_
  rw [map_mul]
  exact mul_le_mul (h.2 i k) (g.2 k j) (ν.nonneg _) h.1

lemma mulVec [Fintype X] [Fintype Y] (h : EntrywiseNormBound M a) (y : Y → F) :
    vectorSupNorm (M *ᵥ y) ≤ a * vectorSupNorm y := by
  have g := h.mul (col (Y := Unit) y)
  exact vectorSupNorm_le g.1 (fun i => g.2 i ())

lemma kronecker {N : Matrix Z W F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N b) :
    EntrywiseNormBound (M ⊗ₖ N) (a*b) := by
  refine ⟨mul_nonneg h.1 g.1, ?_⟩
  rintro ⟨i,i'⟩ ⟨j,j'⟩
  rw [Matrix.kronecker_apply, map_mul]
  exact mul_le_mul (h.2 i j) (g.2 i' j') (ν.nonneg _) h.1

lemma kronecker_one [DecidableEq Z] (h : EntrywiseNormBound M a) :
    EntrywiseNormBound (M ⊗ₖ (1 : Matrix Z Z F)) a := by
  simpa only [mul_one] using h.kronecker (one (X := Z))

lemma one_kronecker [DecidableEq Z] (h : EntrywiseNormBound M a) :
    EntrywiseNormBound ((1 : Matrix Z Z F) ⊗ₖ M) a := by
  simpa only [one_mul] using (one (X := Z)).kronecker h

lemma pi [Fintype I] {A B : I → Type}
    {M : ∀ i, Matrix (A i) (B i) F} {a : I → ℝ} (h : ∀ i, EntrywiseNormBound (M i) (a i)) :
    EntrywiseNormBound (Matrix.of (fun (x : ∀ i, A i) (y : ∀ i, B i) => ∏ i, M i (x i) (y i))) (∏ i, a i) := by
  refine ⟨Finset.prod_nonneg (fun _ _ => (h _).1), fun x y => ?_⟩
  rw [Matrix.of_apply, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => ν.nonneg _) fun _ _ => (h _).2 _ _

end EntrywiseNormBound

lemma EntrywiseNormBound.le [Fintype X] [Fintype Y] {M : Matrix X Y F} {a}
    (h : EntrywiseNormBound M a) : matrixMaxNorm M ≤ a := (entrywiseNormBound_iff ..).mp h

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

@[simp] lemma matrixMaxNorm_zero : matrixMaxNorm (0 : Matrix X Y F) = 0 := vectorSupNorm_zero

lemma matrixMaxNorm_pos {M : Matrix X Y F} (h : M ≠ 0) : 0 < matrixMaxNorm M :=
  vectorSupNorm_pos fun h' => h (Matrix.ext fun i j => congrFun h' (i,j))

@[simp] lemma matrixMaxNorm_neg (M : Matrix X Y F) : matrixMaxNorm (-M) = matrixMaxNorm M :=
  vectorSupNorm_neg (vec M)

lemma matrixMaxNorm_smul (c : F) (M : Matrix X Y F) :
    matrixMaxNorm (c • M) = ν c * matrixMaxNorm M :=
  vectorSupNorm_smul c (vec M)

lemma matrixMaxNorm_one_le [DecidableEq X] : matrixMaxNorm (1 : Matrix X X F) ≤ 1 :=
  EntrywiseNormBound.one.le

@[simp] lemma matrixMaxNorm_one [Nonempty X] [DecidableEq X] :
    matrixMaxNorm (1 : Matrix X X F) = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact le_antisymm matrixMaxNorm_one_le (by simpa using norm_le_matrixMaxNorm (1 : Matrix X X F) x x)

lemma matrixMaxNorm_add_le_max : IsNonarchimedean (matrixMaxNorm : Matrix X Y F → ℝ) :=
  fun M N => vectorSupNorm_add_le_max (vec M) (vec N)

lemma matrixMaxNorm_add_le (M N : Matrix X Y F) :
    matrixMaxNorm (M + N) ≤ matrixMaxNorm M + matrixMaxNorm N :=
  vectorSupNorm_add_le (vec M) (vec N)

lemma matrixMaxNorm_sub_le (M N : Matrix X Y F) :
    matrixMaxNorm (M - N) ≤ matrixMaxNorm M + matrixMaxNorm N := by
  simpa [sub_eq_add_neg] using matrixMaxNorm_add_le M (-N)

lemma matrixMaxNorm_mul_le (M : Matrix X Y F) (N : Matrix Y Z F) :
    matrixMaxNorm (M * N) ≤ matrixMaxNorm M * matrixMaxNorm N :=
  ((EntrywiseNormBound.norm M).mul (.norm N)).le

@[simp]
lemma matrixMaxNorm_transpose (M : Matrix X Y F) :
    matrixMaxNorm Mᵀ = matrixMaxNorm M :=
  vectorSupNorm_comp_equiv (vec M) (Equiv.prodComm _ _)

lemma matrixMaxNorm_submatrix_le (M : Matrix X Y F) (f : Z → X) (g : W → Y) :
    matrixMaxNorm (M.submatrix f g) ≤ matrixMaxNorm M :=
  ((EntrywiseNormBound.norm M).submatrix f g).le

lemma matrixMaxNorm_submatrix_equiv (M : Matrix X Y F) (f : Z ≃ X) (g : W ≃ Y) :
    matrixMaxNorm (M.submatrix f g) = matrixMaxNorm M :=
  vectorSupNorm_comp_equiv (vec M) (Equiv.prodCongr f g)

@[simp] lemma matrixMaxNorm_reindex (f : X ≃ Z) (g : Y ≃ W) (M : Matrix X Y F) :
    matrixMaxNorm (M.reindex f g) = matrixMaxNorm M :=
  matrixMaxNorm_submatrix_equiv M f.symm g.symm

lemma matrixMaxNorm_kronecker (M : Matrix X Y F) (N : Matrix Z W F) :
    matrixMaxNorm (M ⊗ₖ N) = matrixMaxNorm M * matrixMaxNorm N :=
  (vectorSupNorm_comp_equiv (tmul (vec M) (vec N)) (Equiv.prodProdProdComm X Z Y W)).trans
    (vectorSupNorm_tmul _ _)

end

section Compatibility
variable {F : Type} [NormedField F] [UltrametricAbsoluteValue F] [UltrametricAbsoluteValue.IsNorm F]

lemma continuous_absoluteValue : Continuous (ν : F → ℝ) := by
  simpa [show ⇑ν = (norm : F → ℝ) from funext UltrametricAbsoluteValue.IsNorm.eq] using
    (continuous_norm : Continuous (norm : F → ℝ))

variable [Fintype X] [Fintype Y]

lemma vectorSupNorm_eq_norm (x : X → F) : vectorSupNorm x = ‖x‖ := by
  apply le_antisymm
  · exact vectorSupNorm_le (norm_nonneg _) (fun i => (IsNorm.eq _).trans_le (norm_le_pi_norm x i))
  · exact (pi_norm_le_iff_of_nonneg (vectorSupNorm_nonneg _)).mpr
      fun i => (IsNorm.eq _).symm.trans_le (norm_le_vectorSupNorm _ _)

@[fun_prop]
lemma continuous_vectorSupNorm : Continuous (vectorSupNorm : (X → F) → ℝ) := by
  rw [funext vectorSupNorm_eq_norm]
  exact continuous_norm

@[fun_prop]
lemma continuous_matrixMaxNorm : Continuous (matrixMaxNorm : Matrix X Y F → ℝ) := by
  unfold matrixMaxNorm vec; fun_prop

end Compatibility

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
