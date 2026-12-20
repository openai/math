module
public import OAI.NumberTheory.ShaFiniteness.Bin.Full
public import OAI.NumberTheory.ShaFiniteness.FS.ResCharge

/-!
# Remnant restrictions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} (b : S.Bin) (s t : S.menu)

abbrev res : b.spanObj s ⟶ₒ b.spanObj t := b.patch s t (S.res s t)

abbrev rhot (u) : b.spanLoc s u ⟶ₜ b.spanLoc t u := b.patchHot s t u (S.rhot s t u)

variable {s t} (k : t.val.Thin s.val)
include k

theorem res_vLo : (S.res s t).map (b.vLo s) = b.vLo t :=
  b.fine_lo.res_view k

theorem res_vHi : (S.res s t).map (b.vHi s) = b.vHi t :=
  b.fine_hi.res_view k

theorem res_intervalMap : b.res s t =
    (S.res s t).intervalMap _ _ _ _ (b.res_vLo k).le (b.res_vHi k).le :=
  Hom.patch_eq _ _

theorem rsync (w w' u) :
    (b.span s w).Sync (b.span t w') (b.res s t) u (b.rhot s t u) :=
  b.sync_patch s t w w' u (b.res_vLo k).le (b.res_vHi k).le
    (b.valid.spec_res_charged k _ _ _).sync

theorem sends_rhot (u) {L K} (h : (S.rhot s t u).Sends L K) :
    (b.rhot s t u).Sends (b.ind s u L) (b.ind t u K) :=
  h.patch _ _ ((S.rsync k 0 0 u).carries (b.res_vLo k).le)
    ((S.rsync k 0 0 u).carries (b.res_vHi k).le)

variable {b} {e : Gate →* Gate} (h : b.Respects e)

theorem Respects.rhot_base (u) :
    (b.rhot s t u).Sends ((h.slot s).base u) ((h.slot t).base u) :=
  b.sends_rhot k u (b.valid.rhot_bases k u)

theorem Respects.rhot_enf (u) :
    (b.rhot s t u).Sends ((h.slot s).enf u) ((h.slot t).enf u) :=
  b.sends_rhot k u (b.valid.rhot_enfs k u)

theorem Respects.res_act {T : D.Bop} (r : T.Rat) :
    (b.res s t).comp ((h.slot s).act T) = ((h.slot t).act T).comp (b.res s t) := by
  have l := Hom.comp_patch (b.res_vLo k).le (b.res_vHi k).le
    (h.stable_vLo s r) (h.stable_vHi s r)
  rw [S.res_act k (r.rename h.inj)] at l
  exact l.trans (Hom.comp_patch (h.stable_vLo t r) (h.stable_vHi t r)
    (b.res_vLo k).le (b.res_vHi k).le).symm

end OAI.NumberTheory.ShaFiniteness.FS.Bin
