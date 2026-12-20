module

public import OAI.NumberTheory.ShaFiniteness.Via.Theory
import OAI.NumberTheory.ShaFiniteness.Via.Extra
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal

/-!
# Construction of cabinet portals

* `Theory`: statement in interface form. The only assumptions from the
  input weighted rows are fit (reads of dimensions, bounds for ordinary
  fees, and evaluation surjectivity eventually at some fixed width per
  slot).
* `Fit`: the bundle families for slots and section spaces therefore fit
  the degree relaxation apparatus (see `Bundle.Portal`). In particular
  fit of a slot at any width follows by comparison with its bundle at a
  higher width.
* `Board`: via cold and hot links, receive the limit actions and lattices
  for one slot. Take target bundles from degree relaxation on this slot
  face, using `Pair.sync` to get synchronization in the target.
* `Plate`: calibration via exact reads of rate (see `Flow`), full slot
  data including integral arrows on separation lattices, using
  compatible relaxation even after modification.
* `Square`: build a whole square including section spaces and restriction
  arrows.
* `Ordinary`, `Extra`: semicontinuity. The ordinary fee accommodates
  even the normalization bias; probe degree loses at most this same bias,
  also when computed after shrinking lattices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

theorem cabinetPortalTheory [StagePortalTheory] : CabinetPortalTheory where
  create {I D s A M} hs f := by
    obtain ⟨R,hR,⟨P⟩⟩ := WCPortal.create s hs (fun i => (A i).W) D.wt_pos ⟨_,f.fits_V 0⟩
    obtain ⟨L⟩ := P.has_receive f
    exact ⟨L.square, rfl, ⟨{
      sub := f.sub
      cold := P.cold
      vLink := L.v
      sLink := L.c
      map_ev _ _ := rfl
      map_send _ _ _ := rfl
      map_act _ _ := rfl
      map_res _ _ := rfl
      neutral w _ := (P.pass (L.ready w)).neutral (fun i => (A i).neutral w)
      cal t := (L.slot t).cal
      fee_le := L.fee_le
    }⟩⟩

end OAI.NumberTheory.ShaFiniteness
