/- Changed for OAI.NumberTheory.EllipticRank: monochrome, now incl extra grid -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.WakeDigit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Params Obj

namespace Boat
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s : Slot} {x y h : ℝˢ}

lemma launch₂_kernel (hp : z.Has p) (hs : z.Live s) (hx : z.Width x) :
    z.red₂ p (z.ev s x).ker.zone ≤ (z.launch₂ s p x).ker.zone := by
  have f := z.plot_launch₂ hp hs hx.strip
  rw [f.source.mark_zone f.ker f.low.pull]
  refine le_inf (z.Q.red_mono p (z.ev s x).ker.hi)
    ((z.monochrome hp (.inl hs) hx).trans (z.hot_mono hp le_sup_right ?_))
  rw [Rod.pull_iff,Rod.sends_one]
  exact sup_le (z.ghost_for ..) f.target.low

variable (hs : z.Extra s)
include hs

omit [Fair z] in
private lemma pitch {c : z.Cell p} (t : c.Lit s) : c.pitch s < s.b := by
  have l : s.b ≤ z.bar := by trop [hs.2.2]
  standardize with t l; exact (Atlas.Chip.freq_lit t l).2

variable (hp : z.Has p)
include hp

-- As master_plain, sea_plain
omit [Fair z] in
private lemma shadow : z.sea ≤ z.stroke 8 ◃ z.plain (p := p) s := by
  have e : z.earth ≤ z.plain (p := p) s := by rw [plain_eq]; exact le_sup_left
  rw [sea_formula]
  refine sup_le ((Wind.mono _ e).trans (z.ballast_vs_gust (fun c k => ?_))) (Wind.mono _ e)
  have l : z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  rw [flag_canon,mul_one]
  have := z.pitch hs k
  obtain ⟨t,_,b⟩ := hs
  unfold loft at t
  trop [z.beats_full p c,z.ask_approx hp s]

lemma aux (e : x = s.t * p.log) (ny : 0 ≤ y) (nh : 0 ≤ h)
    (mh : h ≤ z.bar) (l : z.G.res (y + h*s.b) < z.G.res x) (ly : y ≤ x) :
    z.onMiddle p (z.ev s x).ker ≤ z.levelArc s p x y (z.G.res h) := by
  have md : z.d.Mod z.loft := by
    unfold d loft; rw [z.space]; simp only [Bool.cond_true]; trop
  have hx : z.Width x := by trop [hs.1]
  have hy : z.Width y := by trop
  let j := z.step p y
  let d := z.pulse p h
  have beat : z.Beats d h := z.beats_pulse nh p
  have plays := z.plays_of_beats beat (by trop)
  have k := z.stock_grid (z.shadow hs hp) j d fun c t => by
    have le : c.height (d c) * c.pitch s ≤ c.height (d c) * s.b :=
      mul_le_mul_of_nonneg_left (z.pitch hs t).le (by trop)
    have cost : z.fare p j =ₐ[z.G.v] y := z.step_approx hp ny
    have fee := (beat c).mul_right (show z.G.Mod s.b from by trop [hs.2.2])
    have ax : z.ask p s =ₐ[z.G.v] x := by rw [e]; exact z.ask_approx hp s
    have my : z.G.Mod (y + h*s.b) := by trop [hs.2.2]
    have mx : z.G.Mod x := by trop
    rtrop only [le,l,fee,ax,cost,my,mx]

  have ghost : z.ghost s ⊔ z.sea ≤ z.stroke 2 ◃ z.grid j d (z.plain s) :=
    sup_le (by rw [grid_plain, Wind.sup, ghost_wind]; exact le_sup_left)
      (z.sea_grid (z.shadow hs hp) j d)

  intro o u prev
  obtain ⟨v,m,rfl⟩ := Hom.mem_image.mp prev
  induction v using El.ind with | view w n =>
  rw [Hom.mem_preimage,Sub.inc_view,Sub.view_mem] at m
  have low : (z.onDouble p (z.ev s x).ker).zone ≤ z.red₂ p (z.ev s x).ker.zone :=
    sup_le inf_le_left (show (⊥ : z.H.Zone z.w) ≤ _ from bot_le)
  have wh := z.monochrome hp (.inr hs) hx (low m)
  have a := (z.dyeHot_member hp le_sup_right wh).mono ghost
  rw [Sheets.slice,Sub.proj_view]
  exact (z.marks_levelArc s hx.strip (z.step_digits hp hy.strip) plays n).mpr
    ((hue_inf.mpr ⟨a,(z.master_fitsY hp hx.strip).hue n⟩).mono k)

end Boat
end OAI.NumberTheory.RankCircuits.Square
