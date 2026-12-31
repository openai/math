module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Promise
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueWard

/-!
# Flat reward

A criterion for calm at final sampling. In entries reading a family of
passbooks for a fixed rig, we need matching seed assignments through
the scalar ward.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab _root_.Filter Collapse
open Venue (Crew mix)
open Till

variable {σ I : Type} {L : Lab σ} {d : Direction L}
    {A : Scene L} {U : UFrame I} {B : I → Scene L} {m n : Seal.Mode}
    {F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C}
    {P : ∀ i, (B i).Passbook d} {r : ℝ} {dim : ℕ}

def Reward (A : Scene L) (m : Seal.Mode) (U : UFrame I) (B : I → Scene L)
    (n : Seal.Mode) (P : ∀ i, (B i).Passbook d)
    (F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C) : Prop :=
  ∃ g, A.Promise m U B n (fun i => (P i).till.home) g (fun i => (P i).seed) F ∧
    ∀ v, (arrow U (fun i => (P i).till) d.desk.top).Ward (g.obj v)

structure Passbook.Flush {A : Scene L} (P : A.Passbook d) (m : Seal.Mode)
    (dim : ℕ) : Prop extends P.Valid m dim where
  one : A.SoldAt m P.till.home d.old P.seed 1
  scalar : ∀ X, Nonempty (X ≅ (P.till.mark d.desk.top).obj X)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
