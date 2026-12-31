module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Socket
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport

/-! Naturality through a socket -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable {a : Tube l H M} {d : Bool}
variable {p q s r : Batch M.N} {k : Road s r} {v w : Grain M.N}

theorem Pad.flick (x : (a.dial s).Pad d p v) (y : (a.dial r).Pad d p v)
    (f : Tape M s r) :
    Carry x.iso y.iso ((a.trip (a.flick (load p v))).edge f)
      ((a.trip (a.flickJoint d p v)).edge f) := by
  apply a.send_square y.fare x.surface
  exact Eventually.of_forall fun t => by
    change (((f.wr (load p v).box).wr (a.tick t)).seq _).Same a.U
      ((cube d p s v (a.tick t)).seq (dyn d p ((f.wr v.box).wr (a.tick t))))
    rw [cube_s]

namespace Bolt
variable {m : a.Manifest} (h : a.Bolt d m k p v)
include h

theorem plug : a.Plug k (load p v) where
  ok := h.pad.mono fun _ l => ⟨l.1.fare, l.2.fare⟩
  valid := (h.pad.and h.valid).mono fun f l => (l.1.1.flick l.1.2 f).iff_iso.mpr l.2

theorem feed :
    Carry h.plug.iso h.deck ((a.dial s).feed d p v) ((a.dial r).feed d p v) :=
  k.carry _ _ h.plug.valid h.valid (fun s => (a.dial s).feed d p v)
    (h.pad.mono fun f l => (l.1.flick l.2 f).hom.symm)

end Bolt

variable {R S : Region M}

theorem tap_flick {f : Tape M s r} {g : Shoot M v w}
    (fu : f.Uses a.U R) (gu : g.tape.Uses a.U S) (h : Apart a.U R S) (t : T) :
    (((a.dial s).tap g t).seq ((a.flick w).edge f t)).Same a.U
      (((a.flick v).edge f t).seq ((a.dial r).tap g t)) := by
  simp only [tap, dial, flick, ← Tape.wr_seq]
  exact (fu.interchange gu h).symm.wr _

abbrev roadUses (U : UFrame I) (R : Region M) (k : Road s r) :=
  k.All fun f => f.Uses U R

theorem Plug.stroke (x : a.Plug k v) (y : a.Plug k w)
    (ku : roadUses a.U R k)
    {g : Shoot M v w} (gu : g.tape.Uses a.U S) (h : Apart a.U R S) :
    Carry x.iso y.iso ((a.dial s).stroke g) ((a.dial r).stroke g) := by
  refine k.carry _ _ x.valid y.valid (fun s => (a.dial s).stroke g) ?_
  exact (ku.and (x.ok.and y.ok)).mono fun _ l =>
    a.send_square l.2.2.1 l.2.1.2 (Eventually.of_forall (tap_flick l.1 gu h))

namespace Bolt
variable {m n : a.Manifest} (x : a.Bolt d m k p v)

theorem along (y : a.Bolt d n k p w) (ku : roadUses a.U R k)
    {g : Shoot M v w} (gu : g.tape.Uses a.U S) (h : Apart a.U R S) :
    Carry x.deck y.deck ((a.dial s).along d p g) ((a.dial r).along d p g) := by
  refine k.carry _ _ x.valid y.valid (fun s => (a.dial s).along d p g) ?_
  apply (ku.and (x.pad.and y.pad)).mono
  intro s r f l
  refine a.send_square l.2.2.1.surface l.2.1.2.surface ?_
  exact Eventually.of_forall fun t => by
    simp only [flickJoint]
    rw [← dyn_seq, ← dyn_seq]
    exact dyn_same d (tap_flick l.1 gu h t) _

theorem across (y : a.Bolt d n k q v) (ku : roadUses a.U R k)
    {g : Tape M p q} (gu : g.Uses a.U S) (h : Apart a.U R S) :
    Carry x.deck y.deck ((a.dial s).across d g v) ((a.dial r).across d g v) := by
  refine k.carry _ _ x.valid y.valid (fun s => (a.dial s).across d g v) ?_
  apply (ku.and (x.pad.and y.pad)).mono
  intro s r f l
  refine a.send_square l.2.2.1.surface l.2.1.2.surface ?_
  exact Eventually.of_forall fun t =>
    swap d gu ((l.1.wr _).wr _) h.symm

