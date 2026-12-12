module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLStatement
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMicroInj
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit

/-! # Predicates for supersingular glue

The target of package F will assert these for C the supersingular
functions representation and S the supersingular stalk representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Nat (Primes)

def FunctionsGlue (q : Primes) (C : Rep ℂ (GLAd.Away {q})) : Prop :=
  ∀ (D : Definite {q}) (f : NF 0),
    Nontrivial ((f.away {q}).Hom' C) ↔
      (D.transferOne f).Fixed (Dq.U q) ≠ ⊥

structure StalksGlue (q : Primes) {H : Type*} [Group H]
    (S : Rep ℂ (GLAd.Away {q} × H)) : Prop where
  support (D : Definite {q}) (f : NF 0) :
    Nontrivial (S.mult (f.away {q})) → Nontrivial (D.transferOne f)
  transfer {f g : NF 0} {χ : GLq.X q}
      (hu : GLq.iner q χ = 1)
      (he : (f.loc q).IsEquiv (GLq.twist (g.loc q) χ)) :
    (S.mult (f.away {q})).MicroInj (S.mult (g.away {q}))

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
