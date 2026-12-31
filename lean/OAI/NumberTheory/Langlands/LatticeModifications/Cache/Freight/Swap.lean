module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport

/-! Interchange through freight joint -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac



variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}



variable {p q r s : Batch M.N} {f : Tape M p q} {g : Tape M r s}
variable {R S : Region M} {U : UFrame I}

abbrev Apart (U : UFrame I) (R S : Region M) := ∀ᶠ i in U.f, Disjoint (R i) (S i)

theorem Apart.symm (h : Apart U R S) : Apart U S R := h.mono fun _ k => k.symm

theorem swap (d : Bool) (hf : f.Uses U R) (hg : g.Uses U S) (h : Apart U R S) :
    ((static d f r).seq (dyn d q g)).Same U ((dyn d p g).seq (static d f s)) := by
  cases d
  · exact hf.interchange hg h
  · exact (hg.interchange hf h.symm).symm

theorem static_seq (d : Bool) (f : Tape M p q) (g : Tape M q r) (s) :
    static d (f.seq g) s = (static d f s).seq (static d g s) := by
  cases d
  · exact Tape.wr_seq ..
  · exact Tape.wl_seq ..

theorem dyn_seq (d : Bool) (s) (f : Tape M p q) (g : Tape M q r) :
    dyn d s (f.seq g) = (dyn d s f).seq (dyn d s g) := by
  cases d
  · exact Tape.wl_seq ..
  · exact Tape.wr_seq ..

theorem static_same (d : Bool) {f g : Tape M p q} (h : f.Same U g) (r) :
    (static d f r).Same U (static d g r) := by
  cases d
  · exact h.wr _
  · exact h.wl _

theorem dyn_same (d : Bool) {f g : Tape M p q} (h : f.Same U g) (r) :
    (dyn d r f).Same U (dyn d r g) := by
  cases d
  · exact h.wl _
  · exact h.wr _

