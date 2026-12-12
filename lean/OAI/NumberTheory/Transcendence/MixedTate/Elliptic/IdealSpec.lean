module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theorem

/-! # Explicit independence statement, ideal form (P2, cor:elliptic) -/

@[expose] public section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Groups

/-- Relations on matrix entries of elliptic comparisons over the solvable field.
The prescribed determinants, which lie in that field, give all relations:
the ideal is *generated* by these equations. -/
def IdealStatement : Prop :=
  ∀ {ι : Type} [Finite ι] {A}, Independent (ι := ι) A →
    ∀ X : ι → HSys (Fin 2), (∀ i, (A i).Realizes (X i)) →
      ∃ d : ι → Fsol, (∀ i, (X i).P.val.det = d i) ∧
        ∀ p : MvPolynomial (ι × Fin 2 × Fin 2) Fsol,
          MvPolynomial.aeval (fun t => (X t.1).P t.2.1 t.2.2) p = 0 ↔
          p ∈ Ideal.span (Set.range (fun i =>
            (of fun a b => MvPolynomial.X (i,a,b)).det - MvPolynomial.C (d i)))

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
