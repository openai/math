/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

/-- Dimension calibrated by mass unit; section numerators and denominator
of height zero. Vertical section maps induced by shared track;
radix concatenation. -/
class SectionPage (z : Plates plain) : Prop where

  unit_nonneg : 0 ≤ z.unit

  dim_V_mass {x} :
    z.Width x → (z.V x).dim = z.unit * z.G.res x

  dim_V_bound_mass (x : ℝˢ) :
    (z.V x).dim ≤ z.unit * z.B

  ht_v (x : ℝˢ) : z.height (z.v x) = 0

  ht_den : z.height z.den = 0

  vx_desc {x y A} : z.Pass x y A →
    ∃ h : Descends (z.V x) (z.V y) (z.track A), z.vx x y A = h.hom

  vy₂_desc {p x y A} : z.Has p → z.Pass x y A →
    ∃ h : Descends (z.V₂ x p) (z.V₂ y p) (z.track A), z.vy₂ p x y A = h.hom

  slice_vy {p x y A} : z.Has p → z.Pass x y A →
    ∃ h : (z.vy₂ p x y A).image (z.film x p) ≤ z.film y p,
      (z.slice y p).comp ((z.vy₂ p x y A).subMap _ _ h) =
        (z.vy p x y A).comp (z.slice x p)

  /-- Two windows end-to-end. -/
  vx_radix {x y w} {m : ℕˢ} :
    z.Width x → z.Width y → z.Width w → 0 < m →
    (x + y =ₐ[z.sharp.v] w) → (z.logSize m =ₐ[z.sharp.v] x) →
    ((z.vx x w 1).copair (z.vx y w (z.natMat m))).Bijective

namespace Plates
export SectionPage (unit_nonneg dim_V_mass dim_V_bound_mass ht_v ht_den vx_desc vy₂_desc slice_vy
  vx_radix)
end Plates

end OAI.NumberTheory.RankCircuits.Square
