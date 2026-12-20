/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Letting
public import OAI.NumberTheory.RankCircuits.Assembly.Shelter

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


section
omit [PlaceAPI]

variable {G g : Scale} {n x y : G.R}

/-- A receipt prevents arbitrage. Scalar form for safety. -/
private lemma loss (n0 : Denom g n) (nm : g.Mod n)
    {sec : G.R} {q : ℝ} {err : ℝˢ}
    (base : g.Mod x) (upper : g.Mod ((max y 0 : G.R)))
    (fee : Capped (-sec/n) q)
    (small : err ≺ (n:ℝˢ))
    (delta : g.Mod y → y.val - x.val ≤ₐ[g.v] -sec.val + err) :
    Capped (-x/n - -y/n) q := by
  by_cases h : g.Mod y
  · have e : (-(y-x)).val = - (y.val-x.val) := by simp
    have i := n0.bridge (x:= -(y-x)) (y:=sec)
      (by rw [e]; trop -triggers only [delta h]) small
    rw [neg_neg, sub_div] at i
    rw [neg_div,neg_div,neg_sub_neg]
    exact fee.down i
  · -- If hostile, make comparison at q * n
    have qmod : g.Mod (G.ofReal q * n : G.R) := by rtrop
    have e : -x - -y ≤ G.ofReal q * n := by rtrop
    rw [← sub_div]
    exact (Capped.refl q).down (.of_le ((div_le_iff₀ n0.pos).mpr e))

end


variable {s : Slot}

/-- Gentle slot where literal movements erase tax. -/
structure Gentle (z : Archive) (s : Slot) : Prop where
  good : s.Good z.torque.f
  slim : s.self ≺ s.mu

namespace Gentle
variable (h : Gentle z s)
include h

lemma denom : Denom z.torque.f (Camp.main.G.res s.mu) :=
  (Denom.res (by trop only) s.mu_pos (by trop only [h.good]) (by trop only [h.good])).1

lemma budget : z.torque.f.Mod (Camp.main.G.res s.mu) := by rtrop only [h.good]

lemma slimTax : z.torque.tax s ≺ (Camp.main.G.res s.mu).val := by
  have i := (Denom.res (g:=z.torque.f) (G:=Camp.main.G) (by trop only) s.mu_pos
    (by trop only [h.good]) (by trop only [h.good])).2
  rw [SQ.Fixture.tax]
  trop -triggers only [i,h.slim,z.torque.K_bounds]

lemma unit : (z.main.X s).volumeUnit = Camp.main.G.res s.mu :=
  z.main.volumeUnit_X (by trop only [h.good])


omit [PlaceAPI] h in
private lemma quiet_ratio {G g : Scale} {n x : G.R}
    (d : Denom g n)
    {t a b : ℝˢ} (ht : t ≺ (n:ℝˢ)) (bill : a ≤ 2*t)
    (lo : -a + 0*b ≤ₐ[g.v] x.val) (hi : x.val ≤ₐ[g.v] t + 0*b) :
    x/n ≺ 1 := by
  rtrop [d.pos,d.regular]

lemma quiet [SQ.Passage] : Quiet (z.torque.body s 0) where
  floor := by
    rw [h.unit]
    rtrop only [h.denom.pos,h.denom.regular]
  unit := z.main.volumeUnit_X_eq_dim (by trop only [h.good])
  vol := by
    rw [h.unit]
    exact quiet_ratio h.denom h.slimTax (z.torque.tax_joint s)
      (z.torque.body_vol_lower h.good z.torque.f.mod_zero)
      (z.torque.body_vol_upper h.good z.torque.f.mod_zero)


theorem safe [SQ.Passage] [SQ.PassagePlus] {o q} (d : Ticketed (z:=z) o q) :
    Safe (z.torque.body s 0) (display s o) q := by
  have r := d.receipt h.good
  refine ⟨o.K s.mu,r.fits.up (by trop only),?_,?_,?_⟩
  · trop only [r.billed]
  · change (o.K s.mu).nd (o.Y s) ≺ 1
    trop -triggers only [d.lengthened h.good,show 2 ≤ z.main.G.res gS.v by rtrop only]
  · intro L near
    have fit := near.fits r.fits
    obtain ⟨b,p,m,g⟩ := near
    rw [Curve.Bundle.height,Curve.Bundle.height,h.unit]
    refine loss h.denom h.budget r.billed
      ((z.torque.ceiling_body le_rfl h.good z.torque.f.mod_zero).mod_lift_pos fit)
      (show Capped (-(z.main.sec s.mu).dg (o.K s.mu) / _) q from d.label (by trop only [h.good]))
      (show b*(4*z.torque.tax s) ≺ _ from by trop -triggers only [h.slimTax,m]) ?_
    intro paid
    have neg : ((z.main.sec s.mu).dg L : ℝˢ) ≤ 0 := SQ.Setup.sec_floor L
    trop -triggers only [r.delta p (by trop only [m]) g paid,neg]

end Gentle

theorem Needle.gentle (h : Needle s) : Gentle z s :=
  ⟨by trop only [h.good],by trop only [h.tiny]⟩

theorem Limp.gentle (h : Limp s) : Gentle z s :=
  ⟨by trop only [h],h.2.2⟩
