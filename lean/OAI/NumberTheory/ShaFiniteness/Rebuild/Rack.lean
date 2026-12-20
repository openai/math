module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Radix
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Display
public import OAI.NumberTheory.ShaFiniteness.Bin.Rack

/-!
# The bin cabinet

A bin respecting the surviving gates supplies a cabinet. We now put
together its section spaces with the charged slot intervals constructed
in `Bin`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS.Bin

variable {S : FS D} (b : S.Bin)

theorem res_ev {s t : S.menu} (k : t.val.Thin s.val) (w) :
    (b.res s t).comp (b.ev s w) = b.ev t w := by
  rw [b.ev_patch,b.ev_patch,res,patch,
    Hom.comp_patch (b.res_vLo k).le (b.res_vHi k).le (b.ev_denom ..) (b.ev_numer ..),
    S.res_ev k]

namespace Respects

variable {b} {e : Gate →* Gate} (h : b.Respects e) {f : D.R} {v w : ℝ}
include h

theorem rename_cost (hw : v + f.cost D.n ≤ w) :
    v + (Op.rename e f).cost D.n ≤ w := by rwa [Op.cost_rename h.inj]

theorem desc (hf : f.Good D.n) (hw : v + f.cost D.n ≤ w) :
    b.Descent (Op.rename e f) v w :=
  ⟨S.tape.map_sec_le (hf.rename h.inj) (h.stable_rename hf.rat)
     (b.shift_cost (h.rename_cost hw)) (h.stable_rename_lo hf.rat),
   S.tape.map_sec_le (hf.rename h.inj) (h.stable_rename hf.rat)
     (b.shift_cost (h.rename_cost hw)) (h.stable_rename_hi hf.rat)⟩


theorem ev_send (s) (hf : f.Good D.n) (hw : v + f.cost D.n ≤ w) :
    (b.ev s w).comp (b.send (Op.rename e f) v w) =
      ((h.slot s).vert f).comp (b.ev s v) := by
  rw [b.ev_patch,b.ev_patch,send,
      Hom.comp_patch (b.ev_denom s w) (b.ev_numer s w)
        (h.desc hf hw).denom (h.desc hf hw).numer,
      S.ev_send s (hf.rename h.inj) (b.shift_cost (h.rename_cost hw))]
  exact (Hom.comp_patch (h.stable_vLo_vert s hf.rat) (h.stable_vHi_vert s hf.rat)
    (b.ev_denom s v) (b.ev_numer s v)).symm

abbrev rack : Rack h where
  V := b.stock
  neutral := b.semistable_stock
  ev := b.ev
  integral_ev := b.integral_ev
  surj := b.surj
  inj := b.inj
  send T := b.send (Op.rename e T)
  integral_send hf _ _ hw := (h.desc hf hw).integral (hf.rename h.inj) (h.rename_cost hw)
  ev_send s _ hf _ _ hw := h.ev_send s hf hw
  radix q d w w' hd hw hw' := by
    rw [Op.rename_one,Op.rename_pure e (D.scalar_pow q d).pure]
    exact b.radix q hd hw hw'
  res_ev := b.res_ev

end Respects
end FS.Bin
end OAI.NumberTheory.ShaFiniteness
