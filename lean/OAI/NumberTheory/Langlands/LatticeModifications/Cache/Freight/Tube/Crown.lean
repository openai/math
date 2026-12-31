module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Gate.Bearer

/-! Cash a coupon under overrides -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable {a : Tube l H M} {b : Tube l H N} {d : Bool}
variable {p q s : Batch M.N} {p' q' s' : Batch N.N}
variable {k : Road a.stamp s} {k' : Road b.stamp s'}
variable {m : a.Manifest} {m' : b.Manifest}
variable {r : Road p q} {r' : Road p' q'}
variable {v x : Grain M.N} {v' x' : Grain N.N}
variable (h : a.Raise d m k r v) (h' : b.Raise d m' k' r' v')

/-- Total joint transition with endpoint overrides. -/
abbrev crown (j : (a.dial s).pool d q v ≅ (b.dial s').pool d q' v') :=
  h.deck ≪≫ j ≪≫ h'.deck.symm

/-- Twist coupon gate. -/
abbrev yoke (w : a.Plug k x) (w' : b.Plug k' x')
    (i : (a.dial s).rate x ≅ (b.dial s').rate x') : a.rate x ≅ b.rate x' :=
  w.iso ≪≫ i ≪≫ w'.iso.symm

abbrev legArrow (a : Tube l H M) (d : Bool) (f : Shoot M x (load q v)) :
    a.rate x ⟶ a.pool d q v :=
  a.stroke f ≫ a.feed d q v

variable {g : Gate a b} {j : (a.dial s).pool d q v ≅ (b.dial s').pool d q' v'}

theorem bears_crown_of_bolt (bears : g.Bears (h.bolt.deck ≪≫ j ≪≫ h'.bolt.deck.symm)) :
    g.Bears (crown h h' j) := by
  simpa [crown, Raise.deck] using
    bears.back h.slide.raft h'.slide.raft h.slide.feed h'.slide.feed

theorem bears_crown (w : a.Plug k x) (w' : b.Plug k' x')
    {i : (a.dial s).rate x ≅ (b.dial s').rate x'} (gate : g.Can (yoke w w' i))
    {f : Shoot M x (load q v)} {u : Shoot N x' x'} {f' : Shoot N x' (load q' v')}
    (af : a.ok f) (bu : b.ok u) (bf : b.ok f')
    {R S : Region M} {R' S' : Region N}
    (ku : roadUses a.U R k) (ku' : roadUses b.U R' k')
    (fu : f.tape.Uses a.U S) (uu : u.tape.Uses b.U S') (fu' : f'.tape.Uses b.U S')
    (ap : Apart a.U R S) (ap' : Apart b.U R' S')
    (fi : IsIso ((a.dial s).stroke f))
    (sq : Draw i j ((a.dial s).legArrow d f) ((b.dial s').stroke u) ((b.dial s').legArrow d f')) :
    g.Bears (crown h h' j) := by
  have old := w.stroke h.bolt.plug ku fu ap
  have peg := w'.stroke w' ku' uu ap'
  have new := w'.stroke h'.bolt.plug ku' fu' ap'
  exact bears_crown_of_bolt h h'
    (Gate.Bears.coupon h.slide.pad.ends.2 h'.slide.pad.ends.2 gate
      h.slide.raft.seeds.2 h'.slide.raft.seeds.2 af bu bf (old.iff_iso.mpr fi)
      ((sq.post peg.symm (new.comp h'.bolt.feed).symm).pre (old.comp h.bolt.feed)))

variable {c c' : T → Qty} {z : Recipe a.U a.lamps Z} {z' : Recipe b.U b.lamps Z}

abbrev Raise.Earns (z : Recipe a.U a.lamps Z) (c : T → Qty) :=
  Earn (a.collateral z c _) (a.collateral z c _) h.deck

theorem earn_crown (e : h.Earns z c) (e' : h'.Earns z' c')
    (ej : Earn (a.collateral z c _) (b.collateral z' c' _) j) :
    Earn (a.collateral z c _) (b.collateral z' c' _) (crown h h' j) :=
  e.trans (ej.trans e'.symm)

