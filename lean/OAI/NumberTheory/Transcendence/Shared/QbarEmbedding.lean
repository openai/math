module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Embeddings of algebraic extensions

Two ways of indexing embeddings of algebraic numbers are `qbar →+* ℂ` and `GQ`.
Here is the bridge `galOfEmbedding`.

`qbarEmbeddingEquiv` moves the codomain of embeddings between ℂ and qbar. Of
course all such moves are unique; on number fields the forward direction
agrees definitionally with `Exponential.toQbar`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Move the codomain from ℂ to qbar. -/
def qbarEmbeddingEquiv : (K →+* ℂ) ≃ (K →+* qbar) where
  toFun f := f.codRestrict qbar fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom f.toRatAlgHom)
  invFun f := (algebraMap qbar ℂ).comp f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma coe_qbarEmbeddingEquiv (f : K →+* ℂ) (x) :
    (qbarEmbeddingEquiv K f x : ℂ) = f x := rfl

@[simp] lemma qbarEmbeddingEquiv_symm_apply (f : K →+* qbar) (x) :
    (qbarEmbeddingEquiv K).symm f x = (f x : ℂ) := rfl


/-- Embeddings of qbar as Galois elements. -/
def galOfEmbedding : (qbar →+* ℂ) ≃ GQ where
  toFun f := .ofBijective (qbarEmbeddingEquiv qbar f).toRatAlgHom (AlgHom.normal_bijective ..)
  invFun g := (algebraMap qbar ℂ).comp g.toAlgHom.toRingHom
  left_inv _ := rfl
  right_inv _ := AlgEquiv.ext fun _ => rfl

@[simp] lemma coe_galOfEmbedding (f : qbar →+* ℂ) (x) :
    (galOfEmbedding f x : ℂ) = f x := rfl

@[simp] lemma galOfEmbedding_symm_apply (g : GQ) (x) :
    galOfEmbedding.symm g x = (g x : ℂ) := rfl

@[simp] lemma galOfEmbedding_algebraMap : galOfEmbedding (algebraMap qbar ℂ) = 1 :=
  AlgEquiv.ext fun _ => rfl

@[simp] lemma galOfEmbedding_symm_one : galOfEmbedding.symm 1 = algebraMap qbar ℂ :=
  rfl

omit [Algebra.IsAlgebraic ℚ K] in
lemma exists_embedding_comp (x : K →+* qbar) (y : K →+* ℂ) :
    ∃ σ : qbar →+* ℂ, σ.comp x = y := by
  let := x.toAlgebra
  let := y.toAlgebra
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let f : qbar →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext (fun a => f.commutes a)⟩

end OAI.NumberTheory.Transcendence
