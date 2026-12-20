/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Altitude
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Clear
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

omit [PrismAPI] in
lemma runs_zero : z.runs 0 = 0 := by standardize; simp

omit [PrismAPI] in
@[trop_trigger runs] lemma runs_slot (s : Slot) : z.runs (s.m z.n) =ₐ[z.G.v] s.t := by
  unfold runs
  rw [← ratioBill, ← hintCast_hnatCast]
  trop

omit [PrismAPI] in
@[trop_trigger hintCast] lemma cast_fullBill (s) (p) :
    (z.fullBill s p : ℝˢ) =
      ((z.sepBill s p : ℤˢ) : ℝˢ) + ((z.ratioBill s : ℤˢ) : ℝˢ) := by
  rw [fullBill,hintCast_add]

include hs

lemma density_gust {d : z.Pulse p} {h} (md : z.G.Mod h) (b : z.Beats d h)
    (a) (c : z.Cell p) (hc : c.Lit s) :
    z.density (z.gust d ◃ z.berth s a) (z.berth s a) c =ₐ[z.G.v] h * s.t := by
  rw [←z.delta_eq (z.gust_le ..),delta_gust,hc.panes]
  exact (b c).mul (z.runs_slot s) (by trop [b c]) (by trop)


include hp

lemma vol_gust {d : z.Pulse p} {h} (md : z.G.Mod h) (b : z.Beats d h) (a) :
    z.vol (z.gust d ◃ z.berth s a) (z.berth s a) =ₐ[z.G.v] h * s.mu := by
  rw [Slot.mu,show s.ell = hlog (s.b / s.a) by standardize; rfl,←mul_assoc]
  refine z.integrate_shade hp s.a_pos s.lt.le ?_ (by trop) _ (by standardize; exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · exact s.b_le.trans (by rw [mul_comm]; gcongr <;> trop)
  · intro c hc; exact z.density_gust hs md b a c (Cell.fog_lit.mp hc)
  · intro c hc
    rw [←z.delta_eq (z.gust_le ..),delta_gust,
      Cell.panes_off (Cell.fog_lit.not.mp hc),runs_zero,mul_zero]
    trop

lemma debt_ballast {e} (md : z.G.Mod (z.load e)) (a) :
    z.debt (z.ballast e ◃ z.berth (p := p) s a) (z.berth s a) =ₐ[z.G.v] z.fare p e * s.nu := by
  rw [Slot.nu, ←mul_assoc,debt_eval]
  refine z.altitude_total hp hs (by trop) _ (by standardize; exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · intro c hc
    rw [delta_ballast,hc.panes,div_eq_mul_inv,div_eq_mul_inv]
    exact (((z.runs_slot s).mul_left (by trop)).mul_right (by trop [hc.pitch hs]))
  · intro c hc
    rw [delta_ballast,Cell.panes_off hc,runs_zero,mul_zero,zero_div]
    trop

lemma debt_sep :
    z.debt (z.plain (p := p) s) (z.berth s .sep) =ₐ[z.G.v]
      s.t * s.nu * z.k.diff p / 2 := by
  rw [show s.t * s.nu * z.k.diff p / 2 =
      (z.k.diff p / 2 * s.t ^ 2) * (s.a⁻¹ - s.b⁻¹) by rw [Slot.nu]; ring,debt_eval]
  refine z.altitude_total hp hs (by trop) _ (by standardize; exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · intro c hc
    rw [delta_sep,hc.panes,div_eq_mul_inv _ (Cell.pitch ..),
      div_eq_mul_inv _ (Cell.pitch ..),sq,sq]
    have h := z.runs_slot s
    exact (((h.mul h (by trop) (by trop)).mul_left (by trop)).mul_right (by trop [hc.pitch hs]))
  · intro c hc
    rw [delta_sep,Cell.panes_off hc,runs_zero]
    trop


end Params
end OAI.NumberTheory.RankCircuits.Square
