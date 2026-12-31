module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Defs
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.Period.Classic.Crystalline

/-!
# Crystalline columns: results for use in the rank theorem

Part "Local flags and Witt vectors".

We're in a local setting: Y can be taken to be the representation
repeated and summed, over the chosen finite coefficient field,
restricted to G_L. Write E for the field denoted there by E_p.
Only de Rham is needed here, and no condition on the choice
of basis. `D` uses our BCris model (see Defs); recall Period
Fidelity for the bridge with the classical periods. We state
the results on columns themselves with entries in the classical
ring with coefficients.

This file is part of the closure layer: at the canonical model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

open Period.Classic
open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical

variable (i : G →* Gp p) (Y : FRep E G) {r : ℕ}

section Recipe

/-- Write any dual crystalline period in coordinates (classical ring). -/
def entries (b : Basis (Fin r) E Y.dual) :
    Y.dual.DCris i →ₗ[E] Fin r → E ⊗[ℚ_[p]] C p :=
  (LinearMap.pi fun j => (Algebra.TensorProduct.map (AlgHom.id E E)
    (C.compare p)).toLinearMap.comp (LinearMap.proj j)).comp (coords i Y b)

/-- P° in the period rank theorem. -/
def P (σ : Emb i E) (n : Emb i E → ℤ) (b : Basis (Fin r) E Y.dual) :
    D i Y σ →ₗ[E] Fin r → E ⊗[ℚ_[p]] C p :=
  entries i Y b ∘ₗ tilde i Y σ n

end Recipe

structure Laws : Prop where
  /- Background to reading the definitions. -/
  finite : Finite (Emb i E)
  factors (_ : Emb i E) : Function.Bijective (fun z => fun τ : Emb i E =>
    TensorBase.evalAlg τ z)
  small (σ : Emb i E) : FiniteDimensional E (D i Y σ)
  powers (σ : Emb i E) : CanChoose i Y σ
  coker (σ : Emb i E) : Bridge i Y σ
  /- The split-column property, at any choice. -/
  split (σ : Emb i E) (n : Emb i E → ℤ) (h : Suitable i Y σ n)
      {r : ℕ} (b : Basis (Fin r) E Y.dual)
      (s : ℕ) (a : Fin s → D i Y σ) (ha : LinearIndependent E a) :
    ∃ L : Matrix (Fin s) (Fin r) (E ⊗[ℚ_[p]] C p),
      L * Matrix.of (fun j k => P i Y σ n b (a k) j) = 1
  /- Arranging positivity for all the dual crystalline periods (so applies to P). -/
  twists (m : ℕ) : (twist i Y m).DRAdmissible i
  positivity {r : ℕ} (b : Basis (Fin r) E Y.dual) :
    ∃ M, ∀ m : ℕ, M ≤ m → ∀ x j,
      entries i (twist i Y m) b x j ∈
        (Algebra.TensorProduct.map (AlgHom.id E E) (C.ofPlus p)).range

/-- Laws for any de Rham Y. Recall also that de Rham can be tested
over the algebraic closure of Qp. -/
def Results : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    (i : G →* Gp p), IsOpenMap i → Continuous i → ∀ Y : FRep E G,
    (Y.DRAdmissible i → Laws i Y) ∧
    (∀ e : E →ₐ[ℚ_[p]] QpBar p, (Y.map e.toRingHom).DRAdmissible i ↔ Y.DRAdmissible i)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
