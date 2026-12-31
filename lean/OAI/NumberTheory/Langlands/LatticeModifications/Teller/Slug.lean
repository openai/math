module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Reprints.LinotypeCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway

/-!
# Paying on chosen metal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Lab PIT Wall

namespace Teller

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
variable {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}

namespace Berth

variable (b : Berth M D P) {A : Scene (orthant σ)}
  (i : A.seed.Map b.B.seeds) (Y : Mint b.B.reader.heart)

abbrev tillOver (h : b.B.test.Feasible Y.metal.C) : Till P.dir :=
  Counter.Covenant.cash P b.B.test b.relief Y.metal.price h

/-- The same tester, running the same print/till recipe except using
the specified coefficient realization `Y`. -/
abbrev logOver (h : b.B.test.Feasible Y.metal.C) : A.Passbook P.dir where
  till := b.tillOver Y h
  seed := (b.B.studio.shadow Y).pre i

/-- Also pinned here: feasibility, Euler polynomial and live seed calculation. -/
structure Imprinted (m : Seal.Mode) (n : ℕ) : Prop where
  priced : b.B.test.Priced Y.metal.price n
  draws : b.B.studio.Draws Y (b.B.studio.shadow Y)
  reprints : (b.logOver i Y priced.feasible).Reprints (b.passbook A i) m n
  receipt : (b.tillOver Y priced.feasible).Receipt (b.B.studio.shadow Y) i m

end Berth

class ImprintLaw : Prop where
  imprinted {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {A : Scene (orthant σ)} {i : A.seed.Map b.B.seeds}
    {Y : Mint b.B.reader.heart} {m n} :
    A.Ready → b.On n → b.Paid → (b.passbook A i).Valid m n →
    A.SoldAt m (b.passbook A i).till.home P.dir.old (b.passbook A i).seed 1 →
    Y.Good 1 → b.Imprinted i Y m n

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
