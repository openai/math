module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Pennant
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.StackRoute
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps

/-! Move flags along static stamp-wise ribbons or dynamic shoots. -/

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
omit [Serre.Available]
variable {U : UFrame I} {G : Region M} {p q p' q' p'' q'' : Batch M.N}

theorem Ribbon.seq {f : ∀ t, Tape M (stack t p q) (stack t p' q')}
    {g : ∀ t, Tape M (stack t p' q') (stack t p'' q'')}
    (h : Ribbon U G f) (k : Ribbon U G g) :
    Ribbon U G (fun t => (f t).seq (g t)) where
  uses t := (h.uses t).seq (k.uses t)
  swap r S u ap := by
    rw [Tape.assoc]
    apply ((Tape.Same.refl _).seq (k.swap r S u ap)).trans
    rw [← Tape.assoc, ← Tape.assoc]
    exact (h.swap r S u ap).seq (.refl _)

abbrev convoy (f : Tape M p p') (g : Tape M q q') (t) :
    Tape M (stack t p q) (stack t p' q') :=
  ((f.wl t).wr q).seq (g.wl _)

theorem ribbon_convoy {f : Tape M p p'} {g : Tape M q q'}
    (h : f.Uses U G) (k : g.Uses U G) :
    Ribbon U G (convoy f g) :=
  (ribbon_seed h q).seq (ribbon_test k p')

end

variable {a : Tube l H M} {d : Bool} {m n : a.Manifest}
variable {s t t' p q p' q' : Batch M.N} {v w : Grain M.N}
variable {k : Road a.stamp s} {R S G : Region M}

theorem Raise.flag_ribbon {r : Road t t'}
    (h : a.Raise d m k (stackRoad r p q) v)
    (j : a.Raise d n k (stackRoad r p' q') v)
    (ru : roadUses a.U R r) (ku : roadUses a.U S k)
    (rg : Apart a.U R G) (sg : Apart a.U S G)
    {f : ∀ t, Tape M (stack t p q) (stack t p' q')}
    (hf : Ribbon a.U G f) :
    Carry h.flag j.flag (a.stroke (toll (f t) v)) ((a.dial s).across d (f t') v) :=
  (h.start.across j.start (f t)).trans (h.ribbon j ru ku rg sg hf)

theorem Raise.flag_along {r : Road p q}
    (h : a.Raise d m k r v)
    (j : a.Raise d n k r w)
    (ru : roadUses a.U R r) (ku : roadUses a.U S k)
    (rg : Apart a.U R G) (sg : Apart a.U S G)
    {g : Shoot M v w} (gu : g.tape.Uses a.U G) :
    Carry h.flag j.flag (a.stroke (haul p g)) ((a.dial s).along d q g) :=
  (h.start.along j.start g).trans (h.along j ru ku gu rg sg)

