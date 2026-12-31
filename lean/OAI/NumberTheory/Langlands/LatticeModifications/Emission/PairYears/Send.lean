module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare

/-!
# Width comparison on a sampler
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} [Serre.Available.{0}]
    {P : PairYears K S} {Q : PairYears K T} {b : U.Branch V}
    {k : Shift P.yr b Q.yr} {l : Shift P.wide b Q.wide}
    {r t : ℝ} {c : Seal.Mode} {p : P.yr.Buttons} {q : Q.yr.Buttons} {s : ℕ → ℕ}
    {F G : Face} {m : S.Records} {n : T.Records}

variable {H : J → Type} {Z : ∀ i, UFrame (H i)} {π : (V.bind Z).Reindex U}

abbrev widenRow (P : PairYears K S) (c) (π : (V.bind Z).Reindex U) (F) (m : S.Records) (i) :=
  (P.pull (π.piece i)).widen (Z i) c F (m.pull (π.piece i))

abbrev widenSend (P : PairYears K S) (c) (π : (V.bind Z).Reindex U) (F) (m) :=
  (P.yr.repeatBook π F m c).bup.send (P.wide.repeatBook π F m c).bup id (P.widenRow c π F m)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
