/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Film
public import OAI.NumberTheory.RankCircuits.Rectangle.SectionPage
public import OAI.NumberTheory.RankCircuits.Rectangle.ColdPage
public import OAI.NumberTheory.RankCircuits.Rectangle.FlightPage
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage
public import OAI.NumberTheory.RankCircuits.Rectangle.TrayPage
public import OAI.NumberTheory.RankCircuits.Rectangle.MaskPage
public import OAI.NumberTheory.RankCircuits.Rectangle.DigitPage
public import OAI.NumberTheory.RankCircuits.Rectangle.LensPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

/-- Collect law classes. Additional price bounds `PricePage` separate. -/
class Pages {plain : Bool} (z : Plates plain) : Prop extends
  SectionPage z, ColdPage z, FlightPage z, HotPage z, TrayPage z,
  EdgePage z, MaskPage z, DigitPage z, LensPage z

/-- System with laws. -/
structure Trial (plain : Bool) extends Plates plain where
  pages : Pages toPlates

attribute [instance] Trial.pages

/-- Rebate fee factor. -/
abbrev Chassis.rate (z : Chassis) := z.Q.δ

/-- Normalized trial with small fee and price bounds. -/
structure Factory extends Trial true where
  unit_eq : toChassis.unit = 1
  discount : toChassis.rate.val ≺ₐ[h.v] 1
  price_page : PricePage toPlates

attribute [instance] Factory.price_page

open HX Classical

namespace Factory
variable (z : Factory)

-- Dimension/cost API at final normalization.
theorem dim_V {x} :
    z.Width x → (z.V x).dim = z.G.res x := by
  simpa only [unit_eq, one_mul, mul_one] using z.dim_V_mass (x := x)

theorem dim_V_bound (x : ℝˢ) :
    (z.V x).dim ≤ z.B := by
  simpa only [unit_eq, one_mul, mul_one] using z.dim_V_bound_mass x

theorem ev_pi_dim {x} {I : NSA.Obj.{0}} [z.G.Small I] {s : I → Slot} :
    z.Width x → Legal s → (∀ i, z.Live (s i)) → (∀ i j, i ≠ j → (s i).Apart (s j)) →
    (Hom.pi (fun i => z.ev (s i) x)).range.dim =
      min (z.G.res x) (Scale.sum (fun i => z.G.res (s i).mu)) := by
  simpa only [unit_eq, one_mul, mul_one] using z.ev_pi_dim_mass (x := x) (I := I) (s := s)

theorem rad_rank {s l r} :
    z.Live s → s.Cell l r → ((z.rad s).slice l r).rank = z.G.res (s.muOn l r) := by
  simpa only [unit_eq, one_mul, mul_one] using z.rad_rank_mass (s := s) (l := l) (r := r)

theorem free_Y {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.Y s p m).Free z.B (z.G.res s.mu) := by
  simpa only [unit_eq, one_mul, mul_one] using z.free_Y_mass (s := s) (p := p) (m := m)

theorem radY_rank {s p m a b} :
    z.Live s → z.Has p → z.Valid m → s.Cell a b →
    ((z.radY s p m).slice a b).range.dim = z.B * (z.G.res (s.muOn a b)) := by
  simpa only [unit_eq, one_mul, mul_one] using z.radY_rank_mass (s := s) (p := p) (m := m) (a := a) (b := b)

theorem cost_twist {s p m e} :
    z.Live s → z.Has p → z.Valid m → z.d.Mod (z.load e) →
    z.cost s p (m.twist e) = z.cost s p m - (z.G.res (z.fare p e * s.nu)) := by
  simpa only [unit_eq, one_mul, mul_one] using z.cost_twist_mass (s := s) (p := p) (m := m) (e := e)

theorem dim_changeY {s p m n} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Sub s p m n →
    (z.changeY s p m n).range.dim =
      z.B * (z.G.res s.mu) - (z.cost s p n - z.cost s p m) := by
  simpa only [unit_eq, one_mul, mul_one] using z.dim_changeY_mass (s := s) (p := p) (m := m) (n := n)

theorem free_Y₂ {s p} :
    z.Live s → z.Has p → (z.Y₂ s p).Free (2*z.B) (z.G.res s.mu) := by
  simpa only [unit_eq, one_mul, mul_one] using z.free_Y₂_mass (s := s) (p := p)

theorem tray_dim {s p q m} :
    z.Live s → z.Has p → z.Seat q → z.Valid m →
    (z.tray s p q m).dim = (3*z.B/2) * (z.G.res s.mu) +
      z.cost s p m - (if p = z.q then (z.G.res (z.fare z.q q * s.nu)) else 0) := by
  simpa only [unit_eq, one_mul, mul_one] using z.tray_dim_mass (s := s) (p := p) (q := q) (m := m)

theorem arc_free {p x a b} :
    z.Has p → z.Width x → 0 < a → a ≤ b → b ≤ a*p.num →
    (z.arc p x a b).range.Free z.B ((z.G.res (x * (hlog (b/a) / p.log)))) := by
  simpa only [unit_eq, one_mul, mul_one] using z.arc_free_mass (p := p) (x := x) (a := a) (b := b)

theorem dim_Lens {s t p k} :
    z.Pairing s t p k → (z.Lens s t p).dim = (z.G.res (s.t * t.nu * p.log)) := by
  simpa only [unit_eq, one_mul, mul_one] using z.dim_Lens_mass (s := s) (t := t) (p := p) (k := k)

theorem dim_X {s} (hs : z.Live s) : (z.X s).dim = z.G.res s.mu :=
  z.dim_V hs.mu

theorem dim_v {x} (hx : z.Width x) : (z.v x).dim = z.G.res x :=
  (Zone.dim_obj _).symm.trans (z.dim_V hx)

theorem dim_v_bound (x) : (z.v x).dim ≤ z.B :=
  (Zone.dim_obj _).symm.le.trans (z.dim_V_bound x)

theorem free_V₂ {p x} (hp : z.Has p) (hx : z.Width x) :
    (z.V₂ x p).Free (2*z.B) (z.G.res x) := by
  rw [← z.dim_V hx]; exact z.free_V₂_dim hp _

theorem free_Vy {p x} (hp : z.Has p) (hx : z.Width x) :
    (z.Vy x p).Free z.B (z.G.res x) := by
  rw [← z.dim_V hx]; exact z.free_Vy_dim hp _

end Factory
end OAI.NumberTheory.RankCircuits.Square
