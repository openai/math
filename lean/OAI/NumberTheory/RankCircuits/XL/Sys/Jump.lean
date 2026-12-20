module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Bell
public import OAI.NumberTheory.RankCircuits.XL.Sys.Launch
public import OAI.NumberTheory.RankCircuits.XL.Classic.Signal
public import OAI.NumberTheory.RankCircuits.XL.Classic.Bud

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

class Jump : Prop where
  signal {p : Primes} {seed goal : GRep p} {N : ℕ} (h : Launch seed goal N)
    (bud : Classic.Bud p N seed.trFr) : Classic.Signal p goal.trFr
