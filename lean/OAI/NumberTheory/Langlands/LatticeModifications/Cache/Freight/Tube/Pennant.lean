module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Crown
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.PulseOps

/-! Pulse flying a pennant. Relates canonical rate (dynamic slot) and a flexible model (joint slots after kicks). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube

variable {a : Tube l H M} {b : Tube l H N} {g : Gate a b}
section
variable {p p' : a.Pier Z} {q q' : b.Pier Z}
variable {X X' Y Y' : Germs l H.C}

abbrev Flag (g : Gate a b) (p : a.Pier Z) (q : b.Pier Z)
    (s : a.rate p.v ≅ X) (t : b.rate q.v ≅ Y) (i : X ≅ Y) :=
  {h : Pulse g p q // Carry h.iso i s.hom t.hom}

namespace Flag

variable {s : a.rate p.v ≅ X} {s' : a.rate p'.v ≅ X'}
variable {t : b.rate q.v ≅ Y} {t' : b.rate q'.v ≅ Y'}
variable {i : X ≅ Y} {j : X' ≅ Y'}
variable (h : Flag g p q s t i) (k : Flag g p' q' s' t' j)
variable {f : Shoot M p.v p'.v} {u : Shoot N q.v q.v} {v : Shoot N q.v q'.v}
variable {x : X ⟶ X'} {r : Y ⟶ Y} {y : Y ⟶ Y'}

theorem move (cs : Carry s s' (a.stroke f) x) (cr : Carry t t (b.stroke u) r)
    (ct : Carry t t' (b.stroke v) y)
    (d : Draw i j x r y) : h.val.Move k.val f u v := by
  rw [Pulse.move_iff, ← h.property.determine, ← k.property.determine]
  exact (d.post cr.symm ct.symm).pre cs

theorem carry (cs : Carry s s' (a.stroke f) x) (ct : Carry t t' (b.stroke v) y)
    (d : Carry i j x y) : Carry h.val.iso k.val.iso (a.stroke f) (b.stroke v) := by
  rw [← h.property.determine, ← k.property.determine]
  exact cs.trans (d.trans ct.symm)
end Flag
end

section
variable {d : Bool} {p q s : Batch M.N} {p' q' s' : Batch N.N}
variable {k : Road a.stamp s} {k' : Road b.stamp s'}
variable {r : Road p q} {r' : Road p' q'}
variable {v : Grain M.N} {v' : Grain N.N}
variable {m : a.Manifest} {m' : b.Manifest}
variable {c c' : T → Qty} {z : Recipe a.U a.lamps Z} {z' : Recipe b.U b.lamps Z}

abbrev Raise.flag (w : a.Raise d m k r v) :=
  w.start.iso ≪≫ w.deck

def fly (w : a.Raise d m k r v) (w' : b.Raise d m' k' r' v')
    {j : (a.dial s).pool d q v ≅ (b.dial s').pool d q' v'}
    (bears : g.Bears (crown w w' j))
    (e : w.Earns z c) (e' : w'.Earns z' c')
    (ej : Earn (a.collateral z c _) (b.collateral z' c' _) j) :
    Flag g (a.pier z d p v c) (b.pier z' d p' v' c') w.flag w'.flag j := by
  let h := bears.pulse (earn_crown w w' e e' ej)
  refine ⟨h, ?_⟩
  have f : Carry h.iso (crown w w' j) w.start.iso.hom w'.start.iso.hom := h.entry
  exact f.comp (Carry.left w.deck w'.deck j)

