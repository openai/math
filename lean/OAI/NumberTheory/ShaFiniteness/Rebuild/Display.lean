module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Dispatch
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Descend
public import OAI.NumberTheory.ShaFiniteness.Bin.Span

/-!
# Bin evaluation

At widths at least the stamp width, the denominator sections
map onto the low view. This allows a direct rank calculation using
the two original evaluations, even after further history.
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

variable (s : S.menu)

theorem ev_denom (w) : (S.ev s (b.a+w)).map (b.denom w) ≤ b.vLo s :=
  b.fine_lo.ev_sec _ _ _

theorem ev_numer (w) : (S.ev s (b.a+w)).map (b.numer w) ≤ b.vHi s :=
  b.fine_hi.ev_sec _ _ _

def ev (w : ℝ) : b.stockObj w ⟶ₒ b.spanObj s :=
  (S.ev s (b.a+w)).intervalMap _ _ _ _ (b.ev_denom s w) (b.ev_numer s w)

theorem ev_patch (w) : b.ev s w = (S.ev s (b.a+w)).patch _ _ _ _ :=
  (Hom.patch_eq ..).symm

theorem integral_ev (w) : (b.stock w).Integral (b.span s w) (b.ev s w) :=
  Bundle.fee_intervalMap_of_restrict _ _ _ _ _ _ _ _ _ _ _ _
    (b.valid.ready.integral_sec s b.hi (b.a+w))


variable {w : ℝ}

theorem ev_send_one {v} (hw : v ≤ w) : (b.ev s w).comp (b.send 1 v w) = b.ev s v := by
  rw [b.ev_patch,send,Hom.comp_patch (b.ev_denom s w) (b.ev_numer s w)
    (b.desc_one hw).denom (b.desc_one hw).numer,S.ev_send_one s (by gcongr),b.ev_patch]

theorem surj (hw : s.val.width + b.δ ≤ w) : Function.Surjective (b.ev s w) := by
  rw [← Hom.range_eq_top]
  apply Cut.pre_injective
  have e : (S.ev s (b.a+w)).map (b.numer w) = b.vHi s :=
    b.valid.ev_sec_opt b.fine_hi b.opt_hi s (by linarith)
  rw [Cut.pre_top,ev,Hom.pre_range,e,sup_eq_right.mpr inf_le_left]

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem Valid.ev_sect (k : b.Valid B) (hx : b.Fine X) (w) :
    (b.ev s w).map (b.sect B X w) ≤ b.view s X := by
  have h := hx.good.pre_view s
  unfold pre at h
  rw [ev,Hom.interval_map_le,k.pre_sect hx,h]
  exact hx.cut.ev_sec ..

theorem Valid.kernel_wide (k : b.Valid B) (hx : b.Fine X) (hw : s.val.width ≤ w) :
    len (b.sect B X w ⊓ (b.ev s w).ker) = len (b.sect B X (w - s.val.width)) := by
  have e : (S.ev s (b.a+w)).map (S.tape.sec (B ++ b.H) b.lo (b.a+w)) = b.vLo s :=
    k.append.ev_sec_opt b.fine_lo k.opt_lo s (by linarith)

  apply add_left_cancel (a := len ((b.ev s w).map (b.sect B X w)))
  rw [Hom.rank,k.len_sect hx,k.len_sect hx,ev,Hom.len_interval_map,k.pre_sect hx,gap,
    inf_eq_right.mpr (e.ge.trans (Hom.map_mono _ (S.tape.sec_mono _ hx.lo _))),
    k.append.len_ev_sec hx.cut]
  have d := k.append.len_ev_sec b.fine_lo s (b.a+w)
  rw [e] at d
  rw [d,count,count,add_sub_assoc]
  ring

variable (b) in
theorem inj (hw : w ≤ s.val.width) : Function.Injective (b.ev s w) := by
  have h := b.valid_nil.kernel_wide s b.fine_high le_rfl
  rw [b.sect_top,top_inf_eq,sub_self,b.valid_nil.len_sect b.fine_high,
    b.valid_nil.count_zero b.le le_rfl,len_eq_zero,Hom.ker_eq_bot] at h
  rw [← b.ev_send_one s hw]
  exact h.comp (b.inj_one hw)

theorem Valid.kernel (k : b.Valid B) (hx : b.Fine X) (w) :
    len (b.sect B X w ⊓ (b.ev s w).ker) = len (b.sect B X (w - s.val.width)) := by
  rcases le_total s.val.width w with hw | hw
  · exact k.kernel_wide s hx hw
  · rw [Hom.ker_eq_bot.mpr (b.inj s hw),inf_bot_eq,len_bot,k.len_sect hx,
      k.count_zero hx.lo (sub_nonpos.mpr hw)]

end FS.Bin
end OAI.NumberTheory.ShaFiniteness
