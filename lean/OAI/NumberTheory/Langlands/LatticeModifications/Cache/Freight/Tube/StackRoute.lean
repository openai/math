module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport

/-! Kick roads through a static stack -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube

section
omit [Serre.Available.{0}]

def stackView (p q : Batch M.N) : Tour.View (Tape M) (Tape M) where
  obj s := stack s p q
  edge f := (f.wr p).wr q

variable {U : UFrame I} {s r : Batch M.N} {R S : Region M}

/-- Static stamp switch. -/
abbrev stackRoad (k : Road s r) (p q : Batch M.N) :
    Road (stack s p q) (stack r p q) := k.map (stackView p q)

theorem stackRoad_uses {k : Road s r} (h : roadUses U R k) (p q : Batch M.N) :
    roadUses U R (stackRoad k p q) :=
  (k.all_map (stackView p q) _).mpr (h.mono fun _ u => (u.wr p).wr q)

variable {p q p' q' : Batch M.N}

/-- Natural square through static stamp edges supported apart. -/
structure Ribbon (U : UFrame I) (R : Region M)
    (f : ∀ s, Tape M (stack s p q) (stack s p' q')) : Prop where
  uses s : (f s).Uses U R
  swap {s r : Batch M.N} (g : Tape M s r) (S : Region M) : g.Uses U S → Apart U S R →
    ((f s).seq ((g.wr p').wr q')).Same U (((g.wr p).wr q).seq (f r))

theorem ribbon_seed {f : Tape M p p'} (h : f.Uses U R) (q) :
    Ribbon U R (fun s => (f.wl s).wr q) where
  uses _ := (h.wl _).wr _
  swap g _ u d := by
    rw [← Tape.wr_seq, ← Tape.wr_seq]
    exact (u.interchange h d).symm.wr _

theorem ribbon_test {f : Tape M q q'} (h : f.Uses U R) (p) :
    Ribbon U R (fun s => f.wl (s.mul p)) where
  uses _ := h.wl _
  swap _ _ u d := ((u.wr _).interchange h d).symm

end

variable {a : Tube l H M} {d : Bool} {m n : a.Manifest}
variable {s t t' p q p' q' : Batch M.N} {v : Grain M.N}
variable {k : Road a.stamp s} {r : Road t t'}

theorem Raise.ribbon
    (h : a.Raise d m k (stackRoad r p q) v)
    (j : a.Raise d n k (stackRoad r p' q') v)
    {R S G : Region M} (ru : roadUses a.U R r) (ku : roadUses a.U S k)
    (rg : Apart a.U R G) (sg : Apart a.U S G)
    {f : ∀ t, Tape M (stack t p q) (stack t p' q')}
    (hf : Ribbon a.U G f) :
    Carry h.deck j.deck (a.across d (f t) v) ((a.dial s).across d (f t') v) :=
  Raise.across (stackView p q) (stackView p' q') h j f
    (ru.mono fun g u => hf.swap g R u rg) ku (hf.uses _) sg

