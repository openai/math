/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Run

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


open scoped Foam
open SQ.Setup.Trio

variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

def gap (p : Pair) (X : Wind z) (Y T : Flurries z p) (i) :=
  z.main.G.res weight *
    (outlook z (p.L i) X (T i) - outlook z (p.L i) X (Y i) + (T i).nd (Y i) ^ 2 / 2)



omit [PlaceAPI] in
private theorem finance (s : Slot) (x y u v d : ℝˢ) :
    weight * (-y/(wickRatio*s.nu) + v/2 - (-x/(wickRatio*s.nu) + u/2) + d/2) =
      (αL s * (x - y) + αH * αL s * hiSlot.mu * s.nu * (v-u+d) / 2) / wickRatio := by
  unfold αL αH
  field_simp [(Q_pos 10000000).ne',hiSlot.mu_pos.ne',s.nu_pos.ne']
  ring

omit [PlaceAPI] in
private theorem melt (x y d : ℝˢ) :
    -y/hiSlot.mu + lever*d - -x/hiSlot.mu =
      (tilt*d + αH * (x-y)) / wickRatio := by
  unfold lever αH
  field_simp [(Q_pos 10000000).ne',hiSlot.mu_pos.ne']
  ring

private theorem finish (z : Archive) (p : Pair) {c x : ℝˢ} (small : c ≼ 1)
    (h : x ≤ₐ[z.vf.g.v] c * (trio z p).error) :
    x / wickRatio ≤ₐ[mist.v] 0 := by
  xtrop only [small,h,error_small z p]

namespace Run

variable (r : Run p X Y Z R T)
include r

theorem balance :
    fuel Z R - highCost z X + (gap p X Y T false + gap p X Y T true)
      ≤ₐ[z.main.G.res mist.v] 0 := by
  unfold gap fuel highCost outlook lowCost
  foam +side
  · obtain ⟨c,-,hc,k⟩ := r.response.euler
    rw [finance,finance,melt,← add_div,← add_div]
    exact finish z p hc k
  · exact ((z.hReg low0_low).unit_ok.2.1.mono (pin_G z))
  · exact ((z.hReg low0_low).unit_ok.2.2.mono (pin_G z))
  · xtrop only
  · xtrop only
  · exact (z.lReg (p.low false)).unit_ok.2.1.mono (pin_G z)
  · exact (z.lReg (p.low false)).unit_ok.2.2.mono (pin_G z)
  · trop -triggers only
  · exact (z.lReg (p.low true)).unit_ok.2.1.mono (pin_G z)
  · exact (z.lReg (p.low true)).unit_ok.2.2.mono (pin_G z)
  · exact mist_G z

/-- Signed low-credit gain, multiplied by its scale. -/
theorem gap_ge (i) :
    z.main.G.res weight * ((T i).nd (Y i) ^ 2 / 2)
      ≤ₐ[z.main.G.res mist.v] gap p X Y T i := by
  have k := (r.frost i).outlook_mesh (r.response.gridL i)
  unfold gap
  xrtrop only [k]

theorem gain (i) :
    fuel Z R + z.main.G.res weight * ((T i).nd (Y i) ^ 2 / 2)
      ≤ₐ[z.main.G.res mist.v] highCost z X := by
  have w : 0 ≤ z.main.G.res weight := by xrtrop
  cases i <;> trop -triggers only [r.balance,r.gap_ge false,r.gap_ge true,w]

theorem fuel_le : fuel Z R ≤ₐ[z.main.G.res mist.v] highCost z X := by
  have w : 0 ≤ z.main.G.res weight := by xrtrop
  trop -triggers only [r.gain false,w]

theorem low_hazy [SQ.Passage] [SQ.Tight] (i) :
    (T i).Hazy mist (Y i) := by
  xrtrop only [r.gain i,r.sleet.height,high_fuel r.response.clean.fixed R,
    high_floor (R:=R) r.response.boxH]

end Run

end OAI.NumberTheory.RankCircuits.VF.Forge
