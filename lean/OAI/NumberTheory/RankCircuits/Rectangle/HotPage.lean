/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.Lens.Sized

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

namespace Plates
variable (z : Plates plain)

/-- Local action of powers of p -/
abbrev powY (s : Slot) (p : HPrime) (m : Mode) (e : ℕˢ) :=
  z.verY s p m m (z.powMat p e)

@[legal] theorem legal_powY : Legal z.powY := by unfold powY; legal

end Plates

namespace Params
variable (z : Params)

/-- World projector matrix -/
@[internal] def mask {p : HPrime} (f : IPred (z.k.fin p)) : z.localMat p :=
  ★(by classical exact fun v => if f v then 1 else 0)

end Params

namespace Mode
open Classical
/-- Error flag 0 (ratio), 1 otherwise -/
@[internal] def flag (m : Mode) : ℝˢ := if m.IsRatio then 0 else 1

end Mode

/-- Single-bar hot slots. Lattice picture: free bars changing by
local mode, `fly` giving permitted local actions. Compare power images to
roll images; measure range defect by cost difference. -/
class HotPage (z : Plates plain) : Prop where

  free_Y_mass {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.Y s p m).Free z.B (z.unit * z.G.res s.mu)

  resY_self {s p m} :
    z.Live s → z.Has p → z.Valid m → z.resY s s p m = Hom.id _

  resY_comp {s t p m u} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → u ≤ t →
    (z.resY t u p m).comp (z.resY s t p m) = z.resY s u p m

  resY_surj_canon {s t p} :
    z.Live s → t ≤ s → z.Has p → (z.resY s t p .canon).Surjective

  resY_surj_thick {s t p m} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → t.t = s.t → (z.resY s t p m).Surjective

  resY_ey {s t p x} :
    z.Live s → t ≤ s → z.Has p → z.Width x →
    (z.resY s t p .canon).comp (z.ey s p x) = z.ey t p x

  radY_on {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.radY s p m).On s.a s.b

  resY_radY {s t p m} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → ∀ a,
    (z.resY s t p m).comp (z.radY s p m a) =
      (z.radY t p m a).comp (z.resY s t p m)

  radY_rank_mass {s p m a b} :
    z.Live s → z.Has p → z.Valid m → s.Cell a b →
    ((z.radY s p m).slice a b).range.dim = z.B * (z.unit * z.G.res (s.muOn a b))

  ey_surj {s p x} :
    z.Live s → z.Has p → z.Width x → (s.t * p.log ≤ₐ[z.sharp.v] x) → (z.ey s p x).Surjective

  ey_vy {s p x y A} :
    z.Live s → z.Has p → z.Pass x y A →
    (z.ey s p y).comp (z.vy p x y A) = (z.verY s p .canon .canon A).comp (z.ey s p x)

  fly_one {s p m} :
    z.Live s → z.Has p → z.Valid m → z.fly s p m m 1 = Hom.id _

  fly_add {s p m n A B} :
    z.Live s → z.Has p → z.Valid m → z.Valid n →
    z.Flies s p m n A → z.Flies s p m n B →
    z.fly s p m n (A+B) = z.fly s p m n A + z.fly s p m n B

  fly_mul {s p m n o A B} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Valid o →
    z.Flies s p n o A → z.Flies s p m n B →
    z.fly s p m o (A*B) = (z.fly s p n o A).comp (z.fly s p m n B)

  resY_fly {s t p m n A} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → z.Valid n → z.Flies s p m n A →
    (z.resY s t p n).comp (z.fly s p m n A) = (z.fly t p m n A).comp (z.resY s t p m)

  radY_fly {s p m n A} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Flies s p m n A → ∀ a,
    (z.radY s p n a).comp (z.fly s p m n A) = (z.fly s p m n A).comp (z.radY s p m a)

  fly_mask_le {s p m} :
    z.Live s → z.Has p → z.Valid m → ∀ U f, (z.fly s p m m (z.mask f)).image U ≤ U

  Y_off {s} : ¬ z.Live s → ∀ p m, z.Y s p m = z.Vy s.mu p

  powY_range_le {s p m e h} :
    z.Live s → z.Has p → z.Valid m →
    z.G.Mod h →
    (h * s.b ≤ₐ[z.sharp.v] z.fare p (e : ℕˢ) - s.t * p.log * m.flag) →
    (z.powY s p m e).range ≤ (z.Y s p m).rollIm (z.G.res h)

  le_powY_range {s p m e h} :
    z.Live s → z.Has p → z.Valid m →
    z.G.Mod h →
    (z.fare p (e : ℕˢ) + s.t * p.log * m.flag ≤ₐ[z.sharp.v] h * s.a) →
    (z.Y s p m).rollIm (z.G.res h) ≤ (z.powY s p m e).range

  cost_canon {s p} :
    z.Live s → z.Has p → z.cost s p .canon = 0

  cost_twist_mass {s p m e} :
    z.Live s → z.Has p → z.Valid m → z.d.Mod (z.load e) →
    z.cost s p (m.twist e) = z.cost s p m - (z.unit * z.G.res (z.fare p e * s.nu))

  dim_changeY_mass {s p m n} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Sub s p m n →
    (z.changeY s p m n).range.dim =
      z.B * (z.unit * z.G.res s.mu) - (z.cost s p n - z.cost s p m)

namespace Plates
export HotPage (free_Y_mass resY_self resY_comp resY_surj_canon resY_surj_thick resY_ey radY_on
  resY_radY radY_rank_mass ey_surj ey_vy fly_one fly_add fly_mul resY_fly radY_fly fly_mask_le
  Y_off powY_range_le le_powY_range cost_canon cost_twist_mass dim_changeY_mass)
end Plates

end OAI.NumberTheory.RankCircuits.Square
