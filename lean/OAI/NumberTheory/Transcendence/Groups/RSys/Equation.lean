module

public import OAI.NumberTheory.Transcendence.Groups.RSys.EquationDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Affine.CartierEquation

/-!
# Tensor equations generate the ideal

Apply the Cartier theorem for representation equations to the tensor-equation interface.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set Cartier

variable {n : Type} [DecidableEq n] [Fintype n]
variable (K : Type) [Field K] [Algebra K ℂ]

private theorem tensor_exists_poly (e : TensorExpr) (v w : e.idx n → ℂ)
    (hv : IsRationalPoint K v) (hw : IsRationalPoint K w) (i : e.idx n) :
    ∃ p : MvPolynomial (Bool × n × n) K, ∀ g : GL n ℂ,
      MvPolynomial.aeval (glEntries g) p = ((e.eval g).val *ᵥ v) i - w i := by
  apply (zInducing_glEntries.regular_equivariantOver_iff
    (equivariantOver_glEntries (K := K))).mp
  constructor
  · let f := equationCoeff (e.regular_eval (n := n)) v w i
    exact (regular_iff.mpr f.prop).congr (equationCoeff_apply e.regular_eval v w i)
  · intro σ hσ g
    have : twist σ (e.eval g • v - w) = e.eval (twist σ g) • v - w := by
      rw [twist_sub, twist_gl_smul, e.twist_eval, hv σ hσ, hw σ hσ]
    exact congrFun this i

private theorem span_tensorEquations (P : GL n ℂ)
    (D : ∀ e : TensorExpr, (e.idx n → ℂ) → Prop) (hz : D .one 0)
    (hr : ∀ e v, D e v →
      IsRationalPoint K v ∧ IsRationalPoint K ((e.eval P).val *ᵥ v)) :
    Ideal.span (tensorEquations K P D) = GLRelations K (tensorSolutions P D) := by
  let w (e : TensorExpr) (v : e.idx n → ℂ) := (e.eval P).val *ᵥ v
  have he : (Ideal.span (tensorEquations K P D)).map (glAEval K n) =
      ⨆ (e : TensorExpr) (v : e.idx n → ℂ) (_ : D e v),
        equationIdeal (e.regular_eval (n := n)) v (w e v) := by
    apply le_antisymm
    · rw [Ideal.map_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨p,⟨e,v,hv,i,hp⟩,rfl⟩
      apply Submodule.mem_iSup_of_mem e
      apply Submodule.mem_iSup_of_mem v
      apply Submodule.mem_iSup_of_mem hv
      refine Ideal.subset_span ⟨i, ?_⟩
      apply Subtype.ext
      funext g
      rw [equationCoeff_apply, glAEval_apply]
      exact (hp g).symm
    · refine iSup_le fun e => iSup_le fun v => iSup_le fun hv => ?_
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨p,hp⟩ := tensor_exists_poly K e v (w e v) (hr e v hv).1 (hr e v hv).2 i
      have hp' : p ∈ tensorEquations K P D := ⟨e,v,hv,i,hp⟩
      have he' : equationCoeff (e.regular_eval (n := n)) v (w e v) i = glAEval K n p := by
        apply Subtype.ext
        funext g
        rw [equationCoeff_apply, glAEval_apply, hp]
      rw [he']
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span hp')
  apply eq_GLRelations_of_heap
  · intro p hp
    refine Ideal.subset_span ⟨.one,0,hz,(),?_⟩
    intro g
    rw [mem_GLRelations.mp hp g trivial, mulVec_zero, mulVec_zero, sub_self]
  · rw [he]
    exact heapIdeal_iSup fun _ => heapIdeal_iSup fun _ => heapIdeal_iSup fun _ => heapIdeal_equation ..
  · ext g
    rw [he, mem_zeroLocus_iff]
    simp only [iSup_le_iff, ← mem_zeroLocus_iff, mem_zeroLocus_equationIdeal]
    rfl

public theorem TensorEquationTheorem.assemblyStep : TensorEquationTheorem where
  span := span_tensorEquations
  exists_poly := tensor_exists_poly

end OAI.NumberTheory.Transcendence.Groups
