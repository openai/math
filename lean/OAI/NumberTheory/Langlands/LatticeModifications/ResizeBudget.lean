module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.PaymentCollect

/-!
# Wage transport along enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT _root_.Filter _root_.CategoryTheory Wall Lab Teller
open scoped Ac

section

variable {K : Ac.{0}} [Tensor K] {I : Type}
  {T : Theme I} {x : Years K T}
  {R : Wall.Roster} {S : Wall.Shape R} {U : UFrame I} {a b : x.Layouts}
  {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : T.Records}
  {w : x.Wide} {P : Counter S F}
  {D : Deposit (m.station U F) (x.wide w m) P}

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.redress
    (D : Deposit (m.station U F) (x.wide w m) P) (a : x.Layouts) :
    Deposit (m.station U F) ((x.resize a).wide w m) P := D

theorem moveFits (h : (D.redress a).Fits p s)
    (t : (x.resize b).Grown U p s F m) :
    (D.redress b).Fits p s :=
  ⟨h.toPosted,h.ci,t,h.dim,h.aboard,h.floor,h.shade,h.width⟩

end

class ResizeWageLaw : Prop where
  carry [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type}
    {T : Theme I} {x : Years K T} {R : Wall.Roster} {S : Wall.Shape R}
    {U : UFrame I} {a b p s} {F : Face} {m : T.Records} {w : x.Wide} {P : Counter S F}
    (h : x.Enlarges U a b p s F m)
    (D : Deposit (m.station U F) (x.wide w m) P)
    (f : (D.redress a).Fits p s)
    (c : Seal.Mode) {k} (g : P.dir.Eligible k) :
    (x.enlarge U a b c F m).collect 1 ((D.redress b).passbook.issue c k) =
      (D.redress a).passbook.issue c k

alias Years.Enlarges.carry := ResizeWageLaw.carry

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
