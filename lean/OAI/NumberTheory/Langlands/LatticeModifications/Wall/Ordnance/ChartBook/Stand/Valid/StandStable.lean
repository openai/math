module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.IssueLinear

/-! # Issuance earns the base tariff -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {b : A.ChartBook σ} {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)}
  {a : b.Stand P} {n : Seal.Mode} {dim : ℕ}

theorem Stand.Valid.stable [BookLaw] [SealLaw]
    (h : a.Valid n dim) (hr : P.Ready) (v : (P.sec n).Staffed) :
    (a.bounty n).Stable (tariff dim) where
  funds g _ hy _ _ _ c := (h g).funds v hy c
  isCharge g _ hs := (h g).isCharge hs
  blend g _ _ _ _ hs ht hw e := (h g).issue_blend hr hs.sound ht hw e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
