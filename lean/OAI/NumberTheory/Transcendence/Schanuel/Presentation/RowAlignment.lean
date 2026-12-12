module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues

/-!
# Aligning selected rows
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}
namespace TensorBound

variable [Fintype X] [Fintype Y] [Fintype Z]

open scoped InnerProductSpace

lemma OrthonormalRows.extend {M : Matrix X Y ℂ} (h : OrthonormalRows M)
    (d : Fintype.card (X ⊕ Z) = Fintype.card Y) :
    ∃ U : Matrix (X ⊕ Z) Y ℂ, OrthonormalRows U ∧ ∀ x, U (.inl x) = M x := by
  let v : X ⊕ Z → EuclideanSpace ℂ Y := Sum.elim (fun x => WithLp.toLp 2 (M x)) 0
  let s := Set.range (Sum.inl : X → X ⊕ Z)
  have o : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    rw [PiLp.inner_apply]
    change (M * Mᴴ) y x = _
    simp [h.eq, Matrix.one_apply, eq_comm, Subtype.ext_iff]
  obtain ⟨b,hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by rw [d]; simp)
  refine ⟨Matrix.of (fun t => (b t).ofLp), ?_, fun x =>
    congrArg WithLp.ofLp (hb _ ⟨x,rfl⟩)⟩
  rw [fresh_iff]
  ext x y
  have f := orthonormal_iff_ite.mp b.orthonormal y x
  rw [PiLp.inner_apply] at f
  exact f.trans (by simp [Matrix.one_apply, eq_comm])

lemma bij_of_surj {M : Matrix X Y ℂ} (h : Surj M)
    (d : Fintype.card X = Fintype.card Y) : Bijective M.mulVec :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.mulVecLin)
    (by simp [d])).mpr h,h⟩

lemma ContainsRows.align
    [Fintype A] {M : Matrix Y A ℂ} {F : Matrix X A ℂ}
    (e : ContainsRows M F) (h : OrthonormalRows M) (k : OrthonormalRows F) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (X ⊕ Z) Y ℂ),
      OrthonormalRows U ∧ Fintype.card (X ⊕ Z) = Fintype.card Y ∧
      ContainsRows (U*M) M ∧ (U*M).submatrix Sum.inl id = F := by
  have r : OrthonormalRows (F*Mᴴ) := by
    rw [fresh_iff, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,e.factor h,k.eq]
  let Z := Fin (Fintype.card Y - Fintype.card X)
  have d : Fintype.card (X ⊕ Z) = Fintype.card Y := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le r.surj.dim_bound
  obtain ⟨U,hu,q⟩ := r.extend d
  refine ⟨Z,inferInstance,U,hu,d,fun v hv => ?_,?_⟩
  · apply (bij_of_surj hu.surj d).injective
    rw [mulVec_mulVec,hv,mulVec_zero]
  · refine Eq.trans ?_ (e.factor h)
    ext x y
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, q]
    rfl

open Spectrum

variable [DecidableEq X] {F : Matrix X Y ℂ}

lemma stave_bij (s : LogSVD F) : Bijective (s.left * keys s.pitch).mulVec := by
  refine bij_of_surj (fun v => ?_) rfl
  obtain ⟨u,hu⟩ := s.surjective v
  exact ⟨s.right *ᵥ u, by rw [mulVec_mulVec, ← s.eq_mul, hu]⟩

omit [Fintype Z] in
lemma ContainsRows.stave {M : Matrix Z Y ℂ} (e : ContainsRows M F) (s : LogSVD F) :
    ContainsRows M s.right := by
  intro v h
  apply (stave_bij s).injective
  rw [mulVec_mulVec, ← s.eq_mul, e v h,mulVec_zero]
