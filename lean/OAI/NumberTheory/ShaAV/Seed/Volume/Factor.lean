module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

import OAI.NumberTheory.ShaFiniteness.Adelic.Sections
import OAI.NumberTheory.ShaFiniteness.Adelic.Discriminant

namespace SAV.Volume

open Finset Module

variable {X Z ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]

private lemma sample_det {s : Set X} {v : X → ι → ℂ}
    (h : Submodule.span ℂ (v '' s) = ⊤) :
    ∃ f : ι → X, (∀ j, f j ∈ s) ∧ (Matrix.of fun i j => v (f j) i).det ≠ 0 := by
  obtain ⟨b, hb⟩ := OAI.NumberTheory.ShaFiniteness.exists_basis_subset (Pi.basisFun ℂ ι) h
  choose f hf hfb using hb
  refine ⟨f, hf, ?_⟩

  simp_rw [hfb]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact b.linearIndependent

private lemma test_det {E : Submodule ℂ (X → ℂ)} {T : Set X} {v : ι → X → ℂ}
    (detect : ∀ g ∈ E, (∀ x ∈ T, g x = 0) → g = 0)
    (hv : ∀ j, v j ∈ E) (hli : LinearIndependent ℂ v) :
    ∃ row : ι → X, (∀ j, row j ∈ T) ∧ (Matrix.of fun i j => v j (row i)).det ≠ 0 := by
  suffices Submodule.span ℂ ((fun x i => v i x) '' T) = ⊤ by
    obtain ⟨row, hr, hd⟩ := sample_det this
    exact ⟨row, hr, by rw [← Matrix.det_transpose]; exact hd⟩
  by_contra h
  obtain ⟨c, hc, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let d (i) := c (Pi.single i 1)
  have eq (y) : c y = ∑ i, d i * y i := by
    conv_lhs =>
      rw [show y = ∑ i, y i • Pi.single i 1 by ext; simp [Pi.single_apply]]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have : ∀ i, d i = 0 := Fintype.linearIndependent_iff.mp hli _ (by
    apply detect _ (E.sum_mem fun i _ => E.smul_mem _ (hv i))
    intro x hx
    rw [Finset.sum_apply]
    exact (eq (fun i => v i x)).symm.trans (LinearMap.mem_ker.mp
      (hle (Submodule.subset_span ⟨x, hx, rfl⟩))))
  exact hc (LinearMap.ext fun y => by simp only [eq, this, zero_mul, sum_const_zero]; rfl)

@[expose] public noncomputable def volume (row : ι ⊕ Z → X)
    (k : ι → X → ℂ) (v : Z → X → ℂ) : ℂ :=
  (Matrix.of fun i j => (Sum.elim k v j) (row i)).det

private noncomputable def table (root : Z → X) (v : Z → X → ℂ) : Matrix Z Z ℂ :=
  Matrix.of fun i j => v j (root i)

omit [DecidableEq ι] in
private lemma join_li (root : Z → X) (k : ι → X → ℂ) (v : Z → X → ℂ)
    (hk : LinearIndependent ℂ k) (hk0 : ∀ i z, k i (root z) = 0)
    (hv : (table root v).det ≠ 0) : LinearIndependent ℂ (Sum.elim k v) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit] at hv
  refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at ha
  have ha' : ∀ z, a (.inr z) = 0 := Fintype.linearIndependent_iff.mp hv _ (by
    ext z
    simpa [hk0, table, Matrix.col] using congrFun ha (root z))
  simp only [ha', zero_smul, sum_const_zero, add_zero] at ha
  exact Sum.forall.mpr ⟨Fintype.linearIndependent_iff.mp hk _ ha, ha'⟩

private lemma change (row : ι ⊕ Z → X) (root : Z → X) (k : ι → X → ℂ)
    (E : Submodule ℂ (X → ℂ))
    (kernel : ∀ g ∈ E, (∀ z, g (root z) = 0) → g ∈ Submodule.span ℂ (Set.range k))
    (v u : Z → X → ℂ) (hv : ∀ z, v z ∈ E) (hu : ∀ z, u z ∈ E)
    (hnd : (table root v).det ≠ 0) :
    volume row k u * (table root v).det = volume row k v * (table root u).det := by
  let D := (table root v)⁻¹ * table root u
  have he : table root v * D = table root u := by
    unfold D
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hnd), one_mul]
  have diff j : u j - ∑ i, D i j • v i ∈ Submodule.span ℂ (Set.range k) := by
    apply kernel _ (E.sub_mem (hu j) (E.sum_mem fun i _ => E.smul_mem _ (hv i)))
    intro z
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    calc
      u j (root z) = (table root v * D) z j := by rw [he]; rfl
      _ = _ := sum_congr rfl fun i _ => mul_comm _ _
  choose c hc using fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (diff j)
  let C : Matrix ι Z ℂ := Matrix.of fun i j => c j i
  let M (f : Z → X → ℂ) : Matrix (ι ⊕ Z) (ι ⊕ Z) ℂ :=
    Matrix.of fun i j => (Sum.elim k f j) (row i)
  have mat : M u = M v * Matrix.fromBlocks 1 C 0 D := by
    ext i j
    rcases j with j | j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, M]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, M, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    have := congrFun (sub_eq_iff_eq_add.mp (hc j).symm) (row i)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.trans (congrArg₂ (· + ·)
      (sum_congr rfl fun a _ => mul_comm ..) (sum_congr rfl fun a _ => mul_comm ..))
  change (M u).det * _ = (M v).det * _
  rw [mat, ← he, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, Matrix.det_mul _ D]
  ring

private lemma table_prod (root : Z → X) (p : X → ℂ) (b : Z → X → ℂ) :
    (table root (fun z => p * b z)).det =
      (∏ z, p (root z)) * (table root b).det := by
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.diagonal_mul]
  rfl

/-- A determinant for evaluation on a transverse intersection.

Assumptions:

* `E` is a finite-dimensional space detected by restriction to `T`.
* `K` spans the kernel of evaluation on a finite family of roots.
* `B` (thought of as a spanning set in some *lower* degree) gives
  span all functions on the roots.
* We can multiply `B` into `E` without killing the value at any root, using
  some multiplier `p₀`.

We may thus pick two batches of columns (from `K`, respectively from `B`
and then multiplied by `p₀`) and sample points from `T` to make a
nonvanishing determinant of size at most `finrank ℂ E`. Furthermore the
effect on this determinant of replacing `p₀` with any `p` (still multiplying
`B` into `E`) is exactly proportional to the effect on the product of the
values on the roots. -/
public lemma volume_factor (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E]
    (T : Set X) (detect : ∀ g ∈ E, (∀ x ∈ T, g x = 0) → g = 0)
    (root : Z → X) (K B : Set (X → ℂ))
    (kernel : ∀ g, g ∈ Submodule.span ℂ K ↔ g ∈ E ∧ ∀ z, g (root z) = 0)
    (interp : Submodule.span ℂ ((fun g => g ∘ root) '' B) = ⊤)
    (p₀ : X → ℂ) (hp₀ : ∀ g ∈ B, p₀ * g ∈ E) (hne : ∀ z, p₀ (root z) ≠ 0) :
    ∃ (m : ℕ) (row : Fin m ⊕ Z → X) (k : Fin m → X → ℂ) (b : Z → X → ℂ),
      Fintype.card (Fin m ⊕ Z) ≤ finrank ℂ E ∧
      (∀ i, row i ∈ T) ∧ (∀ i, k i ∈ K) ∧ (∀ i, b i ∈ B) ∧
      volume row k (fun z => p₀ * b z) ≠ 0 ∧
      ∀ p : X → ℂ, (∀ g ∈ B, p * g ∈ E) →
        volume row k (fun z => p * b z) * (∏ z, p₀ (root z)) =
          volume row k (fun z => p₀ * b z) * (∏ z, p (root z)) := by
  let L := Submodule.span ℂ K
  have hL : L ≤ E := fun _ hg => ((kernel _).mp hg).1
  haveI := Submodule.finiteDimensional_of_le hL
  obtain ⟨a, ha⟩ := OAI.NumberTheory.ShaFiniteness.subspace_basis_subset L rfl
  let m := finrank ℂ L
  let k := L.subtype ∘ a
  have hk : LinearIndependent ℂ k :=
    a.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk0 (i) := ((kernel (k i)).mp (a i).property).2
  have hks : Submodule.span ℂ (Set.range k) = L := by
    rw [show Set.range k = _ from Set.range_comp _ _, ← Submodule.map_span,
      a.span_eq, Submodule.map_subtype_top]
  obtain ⟨b, hb, hbdet⟩ := sample_det interp
  change (table root b).det ≠ 0 at hbdet
  have he : (table root (fun z => p₀ * b z)).det ≠ 0 := by
    rw [table_prod]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => hne _) hbdet
  have li := join_li _ _ _ hk hk0 he
  have mem : ∀ i, Sum.elim k (fun z => p₀ * b z) i ∈ E
    | .inl i => hL (a i).property
    | .inr z => hp₀ _ (hb z)
  obtain ⟨row, ht, hd⟩ := test_det detect mem li
  refine ⟨m, row, k, b, ?_, ht, ha, hb, hd, ?_⟩
  · exact (show LinearIndependent ℂ (fun i => (⟨_, mem i⟩ : E)) from
      LinearIndependent.of_comp E.subtype li).fintype_card_le_finrank
  intro p hp
  have aux := change row root k E
    (fun g hg h0 => hks.symm ▸ (kernel _).mpr ⟨hg, h0⟩)
    _ _ (fun z => hp₀ _ (hb z)) (fun z => hp _ (hb z)) he
  rw [table_prod, table_prod, ← mul_assoc, ← mul_assoc] at aux
  exact mul_right_cancel₀ hbdet aux

end SAV.Volume
