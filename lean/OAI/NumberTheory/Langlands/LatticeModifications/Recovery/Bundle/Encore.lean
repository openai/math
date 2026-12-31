module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Flight

/-!
# Recover through paid sections

With readiness of paid scenes one can also read a revival through
sections in those scenes — precisely, through the bounded ultraproduct
of those section categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

variable {H : I → Graph} (j : ∀ i, (b.B i).seed.Map (H i))
    (y : ∀ i, (H i).Rep (b.paid i).C.Obj)

/-- Each paid scene may display a larger quiver than the bare one. -/
abbrev paidScene (i : I) : Scene Q.cone :=
  ⟨b.paid i, H i, y i⟩

abbrev tickets (n : Seal.Mode) (i) := (b.paidScene y i).sec n

abbrev backstage (n : Seal.Mode) := mix U (b.tickets y n)

abbrev spots (n : Seal.Mode) (i) := (b.paidScene y i).see n

/-- Realization of paid sections in the tester, sampled. -/
abbrev spot (n : Seal.Mode) : (b.backstage y n).C ⟶ b.merger.C :=
  mixMap U (b.tickets y n) b.paid (b.spots y n)

variable {G : Graph}

/-- A factorization of a given `l` through paid sections. -/
structure Backstage (k : G.Map A.seed) (s : ∀ i, G.Dap (b.B i).seed)
    (l : (A.sec m).C ⟶ b.merger.C)
    (n : Seal.Mode) (q : (A.sec m).C ⟶ (b.backstage y n).C) : Prop where
  samples : (Catalog.family U (b.tickets y n)).Samples s ((A.gen m).pre k)
    (fun i => ((b.paidScene y i).gen n).pre (j i)) q
  comp : q ≫ b.spot y n = l
  runs : ∀ ⦃z⦄, z ∈ Q.cone.tube →
    q.Shows ((A.sec m).P.price (Q.width z)) ((b.backstage y n).P.price z) 1

/-- Recovery with a paid-section interpretation.
Every witness of `revive` admits the factorization; `l` retains its Ward,
price and square guarantees in `b.Revival`. -/
structure Encore (f : (A.sec m).C ⟶ b.mixFlat.C) (d : ℕ)
    (k : G.Map A.seed) (s : ∀ i, G.Dap (b.B i).seed) :
    Prop extends b.Recovered f d k s where
  paidReady : ∀ᶠ i in U.f, (b.paidScene y i).Ready
  pool (n) : PoolLeg U (b.tickets y n) b.paid (.id _) (b.spots y n) 1
  through {l} :
    b.Revival f l →
    (Catalog.family U b.paid).Samples s ((A.gen m).pre k) (fun i => (b.P i).seed) l →
    ∀ n, ∃ q, b.Backstage j y k s l n q

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle
