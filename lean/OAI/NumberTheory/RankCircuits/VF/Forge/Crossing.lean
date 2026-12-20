/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Reload

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {κ : HX.Sig z.main.G} {C : HX z.main.G κ} {V : C.Obj} {P Z : V.Flag}
variable {u : dial.Pick}

theorem cross_lag
    (e : gust.Tiny (P.nowe Z (-z.main.G.res lag)).val)
    {t} (ht : dial.Inside t) :
    pin.Tiny (((P.cut t).leak ((bump Z).cut t)) / V.volumeUnit).val := by
  have m : z.main.G.Mod t := by
    xtrop only [ht.1,ht.2,dial_mesh.lo,dial_mesh.hi]
  have n : z.main.G.Mod (t-lag) := by xtrop only [m]
  have l := lag_mod z
  have s := P.nowe_shift Z 0 l.neg
  rw [Flag.nowe_zero,zero_add,Scale.res_neg] at s
  have d := div_le_div_of_nonneg_right
    ((P.shift (-lag) l.neg).cut_le_over Z (t-lag-lag) (t-lag) (by xtrop only [n]) n)
    V.volumeUnit_pos.le
  rw [Scale.res_sub n l, sub_sub_cancel, max_eq_left (by xrtrop only []),
    Flag.cut_shift, sub_neg_eq_add, sub_add_cancel, mul_div_assoc, s, ← bump_cut Z ht] at d
  xrtrop only [d,e,V.volumeUnit_pos, (P.cut t).leak_nonneg ((bump Z).cut t)]

theorem jump_cut
    (j : jump ((bump Z).round u) (Z.round u) ≤ z.main.G.res (Q 3100))
    (t) :
    pin.Tiny (((((bump Z).round u).cut t).leak ((Z.round u).cut t)) / V.volumeUnit).val := by
  have d := div_le_div_of_nonneg_right
    (((bump Z).round_on u).mass_le_over (Z.round_on u) dial_mesh.massFloor t)
    V.volumeUnit_pos.le
  rw [mul_div_assoc] at d
  unfold jump at j
  xrtrop only [d,j,V.volumeUnit_pos,
    (((bump Z).round u).cut t).leak_nonneg ((Z.round u).cut t)]

/-- Integrated crossing at one offset controls every rounded cut;
use that the chosen jumps are already priced. -/
theorem crossing (p : P.box amplitude)
    (e : gust.Tiny (P.nowe Z (-z.main.G.res lag)).val)
    (j : jump ((bump Z).round u) (Z.round u) ≤ z.main.G.res (Q 3100))
    (t) :
    pin.Tiny ((((P.round u).cut t).leak ((Z.round u).cut t)) / V.volumeUnit).val := by
  rcases dial.cases t with ht | ht | ⟨i,ht⟩
  · rw [(P.round_on u).low ht,(Z.round_on u).low ht,Sub.leak_self,zero_div]
    xrtrop only []
  · rw [(P.round_on u).high ht,(Z.round_on u).high ht,Sub.leak_self,zero_div]
    xrtrop only []
  · have h : pin.Tiny ((((P.round u).cut t).leak (((bump Z).round u).cut t)) /
        V.volumeUnit).val := by
      rw [(box_dial p).cut_round,(box_dial (bump_box Z)).cut_round,u.snap_cell ht]
      exact cross_lag e (u.has i).inside
    have d := div_le_div_of_nonneg_right
      (((P.round u).cut t).leak_triangle (((bump Z).round u).cut t) ((Z.round u).cut t))
      V.volumeUnit_pos.le
    rw [add_div] at d
    xrtrop -triggers only [h,jump_cut j t,d,
      ((P.round u).cut t).leak_nonneg ((Z.round u).cut t), V.volumeUnit_pos]

end OAI.NumberTheory.RankCircuits.VF.Forge
