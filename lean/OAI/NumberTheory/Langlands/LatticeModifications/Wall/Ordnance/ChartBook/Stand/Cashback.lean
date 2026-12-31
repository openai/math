module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Rebate.RebateCong
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet

/-!
# Cashback to the flat

At a sample, the wages backed out of the frame are calm
given a rebate criterion at each eligible rig.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand

open _root_.CategoryTheory DG Lab Bounty _root_.Filter
open Venue (Crew mix)

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ] {b : A.ChartBook σ}

variable {I : Type} {U : UFrame I}
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {Q : I → _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {m n : Seal.Mode}
    {F : (P.sec m).C ⟶ (mix U (fun i => (Q i).sec n)).C}
    {s : ∀ i, b.Stand (Q i)} {r : ℝ} {dim : ℕ}

def Flush (t : b.Stand P) (m : Seal.Mode) (dim : ℕ) :=
  ∀ ⦃x⦄, b.shelf.Active x → (t.book x).Flush m dim

def Cashback (P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)) (m : Seal.Mode)
    (U : UFrame I) (n : Seal.Mode) (s : ∀ i, b.Stand (Q i))
    (F : (P.sec m).C ⟶ (mix U (fun i => (Q i).sec n)).C) :=
  ∀ ⦃x⦄, b.shelf.Active x → P.Rebate m U Q n (fun i => (s i).book x) F

theorem Cashback.calm [BookLaw] [Price.InitialAPI] [SealLaw]
    (h : Cashback P m U n s F) (a : P.Ready)
    (q : ∀ᶠ i in U.f, (Q i).Ready) (c : Crew U (fun i => (Q i).sec n))
    (p : ∀ᶠ i in U.f, (s i).Flush n dim)
    (f : P.Runs m (mix U (fun i => (Q i).sec n)).P.price r F) :
    ((group U (fun i => (s i).bounty n)).back F r).Calm := by
  intro X
  constructor
  intro x u _ _ hs ht e
  exact congrFun ((h u).cong a q c (p.mono fun _ hi => hi u) f hs ht e) X

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
