module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.CriticalAPI

/-!
# Pivots and residuals
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


variable {u : κ → ι} {v : τ → ι}

lemma submatrix_split (h : D.IsHermitian) (u : κ → ι) (v : τ → ι) :
    D.submatrix (Sum.elim u v) (Sum.elim u v) =
      attach (D.submatrix u u) (D.submatrix u v) (D.submatrix v v) := by
  ext (i|i) (j|j) : 1 <;> try rfl
  exact (h.apply ..).symm

lemma Pos.split (h : Pos D) (he : Function.Injective (Sum.elim u v)) :
    Pos (attach (D.submatrix u u) (D.submatrix u v) (D.submatrix v v)) :=
  submatrix_split h.hermitian u v ▸ h.submatrix he

variable [Fintype κ] [Fintype τ]

lemma Pos.residual (h : Pos D) (he : Function.Injective (Sum.elim u v)) :
    Pos (residual D u v) :=
  (h.split he).schur

omit [Fintype κ] in
lemma Herm.residual (hh : Herm A D) (hp : Pos D) (he : Function.Injective (Sum.elim u v)) :
    Herm A (residual D u v) :=
  (hh.submatrix u).schur (fun _ _ => hh.over ..) (hh.submatrix v) (hp.split he).right

variable [Fintype ι]

lemma factor_split (h : Pos D) (he : Function.Bijective (Sum.elim u v)) (a : ℝ) :
    factor a D = factor a (D.submatrix v v) * factor a (residual D u v) := by
  rw [← factor_perm D (Equiv.ofBijective _ he), show ⇑(Equiv.ofBijective _ he) = Sum.elim u v from rfl,
    submatrix_split h.hermitian]
  exact factor_attach (h.split he.injective) a

lemma inverse_residual (h : Pos D) (he : Function.Bijective (Sum.elim u v)) :
    inverse (residual D u v) = (inverse D).submatrix u u := by
  have h₁ := inverse_perm h (Equiv.ofBijective _ he)
  rw [show ⇑(Equiv.ofBijective _ he) = Sum.elim u v from rfl, submatrix_split h.hermitian,
    inverse_attach (h.split he.injective)] at h₁
  exact congrArg (fun d => d.submatrix Sum.inl Sum.inl) h₁

omit [Fintype ι] in
lemma bijective_pivot (i : ι) :
    Function.Bijective
      (Sum.elim (fun _ : Unit => i) (Subtype.val : Without i → ι)) := by
  constructor
  · rintro (_|j) (_|k) e
    · rfl
    · exact (k.property e.symm).elim
    · exact (j.property e).elim
    · exact congrArg _ (Subtype.ext e)
  · intro j
    by_cases hj : j=i
    · exact ⟨.inl (), hj.symm⟩
    · exact ⟨.inr ⟨j,hj⟩, rfl⟩

lemma Pos.pivot (h : Pos D) (i : ι) : Pos (pivot D i) := by
  classical
  exact h.residual (bijective_pivot i).injective

lemma Herm.pivot (hh : Herm A D) (hp : Pos D) (i : ι) : Herm A (pivot D i) := by
  classical
  exact hh.residual hp (bijective_pivot i).injective

lemma inverse_pivot (h : Pos D) (i : ι) :
    inverse (pivot D i) = (inverse D).submatrix (fun _ => i) (fun _ => i) := by
  classical
  exact inverse_residual h (bijective_pivot i)

lemma pivot_eq (h : Pos D) (i : ι) :
    pivot D i = inverse ((inverse D).submatrix (fun _ => i) (fun _ => i)) := by
  rw [← inverse_pivot h]
  exact (inverse_eq (h.pivot i).inverse_mul).symm

lemma pivot_residual (h : Pos D) (he : Function.Bijective (Sum.elim u v)) (i : κ) :
    pivot (residual D u v) i = pivot D (u i) := by
  rw [pivot_eq (h.residual he.injective), pivot_eq h, inverse_residual h he]
  rfl

lemma pivot_mono (hd : Pos D) (h : PSD (E-D)) (i : ι) :
    PSD (pivot E i - pivot D i) := by
  have he : Pos E := by simpa using hd.add h
  rw [pivot_eq hd, pivot_eq he]
  apply inverse_anti (he.inverse.submatrix (Function.injective_of_subsingleton _))
  exact (inverse_anti hd h).submatrix (fun _ => i)

omit [Fintype κ] [Fintype ι] in
lemma continuousAt_residual (h : Pos (D.submatrix v v)) :
    ContinuousAt (fun D => residual D u v) D := by
  have hc (i j : Type) (p : i → ι) (q : j → ι) :
      ContinuousAt (fun d => Matrix.submatrix d p q) D :=
    (continuous_id.matrix_submatrix p q).continuousAt
  unfold residual schur
  have hi := (continuousAt_inverse h).comp_of_eq (hc _ _ v v) rfl
  have hf : Continuous (fun p : Sq n ι × Sq n τ =>
      p.1.submatrix u u - p.1.submatrix u v * p.2 * (p.1.submatrix u v)ᴴ) := by
    fun_prop
  exact hf.continuousAt.comp (continuousAt_id.prodMk_nhds hi)

lemma continuousAt_pivot (h : Pos D) (i : ι) : ContinuousAt (fun D => pivot D i) D := by
  classical
  exact continuousAt_residual (h.submatrix Subtype.val_injective)

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
