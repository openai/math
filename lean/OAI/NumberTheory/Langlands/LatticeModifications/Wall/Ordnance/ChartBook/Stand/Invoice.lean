module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Invoice

/-!
# Ticket and creator's price
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand

open AG AG.Space Lab WTProgram Peak

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R] [BookLaw] [SealLaw]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {dim : ℕ} {T : Tariff}
    {n : Seal.Mode}
    {a : (A.alcove d).Stand P}
    (paid : (a.bounty n).Pays T) (valid : a.Valid n dim)
    (ready : P.Ready) (staff : (P.sec n).Staffed)
    {X} (x : (A.alcove d).shelf.Active X)
    {θ} (t : P.Ticket n (a.book X).till.home ((A.alcove d).q X).dir.old (a.book X).seed 1 θ)
    {i : R.I} {j : ℕ}
    {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}
    {w : A.D.plaques.weights}
include paid valid ready staff x t

theorem late_price {p : Invoice ((A.alcove d).q X).dir} (b : p.Eligible)
    (bill : ∀ μ, (A.alcove d).Trusted μ → p.read (μ X) = μ.cost i j made w)
    (Z) :
    (a.book X).till.home.late (orthant σ) ((A.alcove d).q X).dir.old
      (fun Y => p.read (fun s => (a.book X).till.register.pay s Y))
      (θ.h.obj Z) =
        (a.bounty n).price i j made Z w :=
  ((valid x).late_invoice ready t b Z).trans (bill _ (paid.trusted Z staff))

theorem late_single_price {s} (b : ((A.alcove d).q X).dir.Eligible s)
    (bill : ∀ μ, (A.alcove d).Trusted μ → μ X s = μ.cost i j made w)
    (Z) :
    (a.book X).till.home.late (orthant σ) ((A.alcove d).q X).dir.old
      ((a.book X).till.register.pay s)
      (θ.h.obj Z) =
        (a.bounty n).price i j made Z w :=
  ((valid x).late_script ready t b Z).trans (bill _ (paid.trusted Z staff))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
