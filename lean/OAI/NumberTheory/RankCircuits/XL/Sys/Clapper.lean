module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Bell
public import OAI.NumberTheory.RankCircuits.XL.Sys.Chime
public import OAI.NumberTheory.RankCircuits.XL.Gal.Frames
import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

lemma knows : Knows := fun h => North.cycl_frob h.symm

lemma chi_Fr {q} (h : q ≠ p) : chi p (Fr q) = q.val := knows h

lemma Bay.diagnostic [Chebot] (b : Bay p) :
    Diagnostic p b.seed.trFr := b.clangs knows

lemma Bay.supply (V : GRep p) (hp : 2 < p.val) (hi : V.Irred) :
    ∃ b : Bay p, b.seed = V ∧ b.anchor.Fits V.bar := by
  obtain ⟨a,f⟩ := V.bar.exists_anchor hp hi
  exact ⟨⟨a,V,fun g => (f.tr g).symm⟩,rfl,f⟩

theorem bell [Chebot] : Bell where
  diagnostic V hp hi := by
    obtain ⟨b,rfl,-⟩ := Bay.supply V hp hi
    exact b.diagnostic
