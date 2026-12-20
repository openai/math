/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Arrival
public import OAI.NumberTheory.RankCircuits.Lens.Length
public import OAI.NumberTheory.RankCircuits.Lens.SlotReading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

section
variable {G : Scale} {x : ℝˢ}

lemma frac_res (mx : G.Mod x) (ix : G.Mod x⁻¹) (px : 0 < x) (r : G.R) :
    r.val / x =ₐ[G.v] (r / G.res x).val := by
  have h : G.Mod (r.val / x) := by rw [div_eq_mul_inv]; exact r.mod.mul ix
  have e := Scale.res_approx h
  rwa [Scale.res_div r.mod mx (by trop), Scale.res_val] at e

lemma frac_res_at {g : Scale} (le : g ≤ G) (mx : G.Mod x) (ix : G.Mod x⁻¹) (px : 0 < x) (r : G.R) :
    r.val / x =ₐ[g.v] (r / G.res x).val := by
  trop -triggers only [le,g.two_le,frac_res mx ix px r]

end

variable {z : Archive} {L T H : Slot} {p : HPrime} {k : ℕˢ}

lemma spread_res (hs : z.main.Live H) (r : T.RadSub H) (U : (z.main.X H).Sub) :
    ((z.main.rad H).spread T U).dim = ((z.main.res H T).image U).dim := by
  have h := (z.main.res H T).dim_inf_ker_add_image U
  rw [z.main.ker_res hs r.le r.t] at h
  exact add_left_cancel ((((z.main.rad H).slice T.a T.b).dim_inf_ker_add_image U).trans h.symm)

namespace Arrival
variable (a : Arrival z L T H p k)

/-- The low hit sees ordinary normalized length, for any cut. -/
theorem lo_mass (U) :
    (a.lo U).dim.val / hitDim L T p =ₐ[gS.v] U.dim.val / L.mu := by
  have q : (z.main.rad L).LowQuote pin L T p k U (a.lo U).dim.val := by
    rw [a.lo_apply]
    exact a.pair.lowProjection.quote
      (z.main.radialModel a.pair.low a.pair.has z.main.valid_canon) (pin_d z) a.reads U
  have s := z.main.rad_sized a.pair.low
  have h := q.len_hit a.pair a.pair.low (.refl L) s a.reads (s.locked_full pin U)
  rw [s.lenShare_full] at h
  have d : hitDim L T p ≠ 0 := a.sized.1.ne'
  rw [AlmostEq, div_sub' d]
  trop -triggers only [d,h,a.error_low]

/-- High sees ordinary length on the tile, for stable cuts. -/
theorem hi_mass (U) (h : z.main.Stable H pin U) :
    (a.hi U).dim.val / hitDim L T p =ₐ[gS.v] ((z.main.res H T).image U).dim.val / T.mu := by
  have s := z.main.rad_sized a.live
  have m := s.length_sized (by trop only [a.good_high]) U
  have q := (z.main.highProjection a.pair a.live a.sub).quote
    (z.main.vlModel a.live a.pair.has z.main.valid_canon) a.sub (pin_d z)
    a.reads a.log (by trop only [a.good_high,m]) h.scalar
  change (z.main.rad H).HighQuote _ _ _ _ _ U (a.hi U).dim.val at q
  have b := q.hit a.pair a.live a.sub s a.reads (h.split.locked T)
  refine AlmostEq.trans (y := (z.main.rad H).lenShare T U) ?_ ?_
  · have d : hitDim L T p ≠ 0 := a.sized.1.ne'
    rw [AlmostEq, div_sub' d]
    trop -triggers only [d,b,a.error_high]
  · rw [← spread_res a.live a.sub]
    have e := (h.split.locked T).lenShare s.toOn (by trop only [a.good_tile])
    trop -triggers only [e,gS_brisk,brisk_pin]
end Arrival

namespace Dawn
variable [PlaceAPI] {o : Output z} (d : Dawn o)
include d

lemma length_val (hL : L.Good pin) (hT : T.Good pin) (u) :
    ((o.Y L).cut u).dim.val / L.mu =ₐ[pin.v] ((o.Y T).cut u).dim.val / T.mu := by
  have e (S : Slot) (hS : S.Good pin) :=
    frac_res_at (pin_G z) (x:=S.mu) (by trop) (by trop) (by trop) ((o.Y S).cut u).dim
  refine (e L hL).trans (AlmostEq.trans ?_ (e T hT).symm)
  rtrop -triggers only [d.length hL hT u,edge_v (pin_G z)]

theorem arrival_mass (a : Arrival z L T H p k) (u) :
    (a.lo ((o.Y L).cut u)).dim.val / hitDim L T p =ₐ[gS.v]
      (a.hi ((o.Y H).cut u)).dim.val / hitDim L T p := by
  refine (a.lo_mass _).trans
    (AlmostEq.trans ?_ (a.hi_mass _ (d.stable a.good_high _)).symm)
  rw [d.res a.good_high a.good_tile a.sub.le]
  trop -triggers only [d.length_val a.good_low a.good_tile u,gS_brisk,brisk_pin]
end Dawn
end OAI.NumberTheory.RankCircuits.VF
