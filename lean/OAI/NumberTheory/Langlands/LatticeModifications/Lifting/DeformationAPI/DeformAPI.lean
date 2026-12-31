module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell
public import OAI.NumberTheory.Langlands.Law.Join

/-!
# A deformation lemma for compatible laws

A reusable substitute for frame-lifting arguments in P4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Law

/-- Given a compatible environment and a differential, the triangular rank
is realizable as a compatible law. -/
class DeformationAPI : Prop where
  deform {A C H : Ac.{0}}
    [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
    (join : JoinPrinciple A)
    [Abel H] [Measured H]
    {S : ActionA C A} {T : ActionA H A}
    (real : Realizable (observeBi T.toBiAF))
    {F G : AF C H}
    {m : BiAI (T.pre F (AF.id A)) (S.post F)}
    {n : BiAI (T.pre G (AF.id A)) (S.post G)}
    {d : Differential F G} (h : d.Respects S T m n) :
    ∃ L, Compatible S L ∧ ∀ {X Y} (f : Mor X Y), L.rk f = d.rank f

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
