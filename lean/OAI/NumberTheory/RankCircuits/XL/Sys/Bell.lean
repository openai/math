module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Localized
public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

/-- Chebotarev detection at irreducible labels. -/
class Bell : Prop where
  diagnostic {p : Primes} (V : GRep p) (hp : 2 < p.val) (h : V.Irred) :
    Diagnostic p V.trFr
