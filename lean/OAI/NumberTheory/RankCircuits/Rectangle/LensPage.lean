/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.FlightPage
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

/-- Lens glue for aligned slots (frequencies shifted by prime powers).
Joint-image, kernel estimates (roll on low side, powers on high side),
compatibility with restrictions and local actions. -/
class LensPage (z : Plates plain) : Prop where

  lo_surj {s t p k} :
    z.Pairing s t p k → (z.lo s t p).Surjective
  hi_surj {s t p k} :
    z.Pairing s t p k → (z.hi s t p).Surjective

  dim_Lens_mass {s t p k} :
    z.Pairing s t p k → (z.Lens s t p).dim = (z.unit * z.G.res (s.t * t.nu * p.log))

  lo_ey {s t p k x} :
    z.Pairing s t p k → z.Width x →
    (z.lo s t p).comp (z.ey s p x) = (z.hi s t p).comp (z.ey t p x)

  ey_joint {s t p k x} :
    z.Pairing s t p k → z.Width x →
    ((s.t + t.t) * p.log = x) →
    ((z.ey s p x).pair (z.ey t p x)).image (z.arc p x s.a s.b).range =
      ((z.lo s t p).copair (-(z.hi s t p))).ker

  le_lo_ker {s t p k} :
    z.Pairing s t p k →
    (z.Y s p .canon).rollIm (z.G.res ((t.t + s.t) * p.log / t.a)) ≤
      (z.lo s t p).ker

  lo_ker_le {s t p k} :
    z.Pairing s t p k →
    (z.lo s t p).ker ≤ (z.Y s p .canon).rollIm (z.G.res ((t.t - s.t) * p.log / t.b))

  le_hi_ker {s t p k e} :
    z.Pairing s t p k →
    ((s.t + t.t / (p.num ^ k)) * p.log ≤ₐ[z.sharp.v] z.fare p (e : ℕˢ)) →
    (z.powY t p .canon e).range ≤ (z.hi s t p).ker

  hi_ker_le {s t p k e} :
    z.Pairing s t p k →
    (z.fare p (e : ℕˢ) ≤ₐ[z.sharp.v] (s.t - t.t / (p.num ^ k)) * p.log) →
    (z.hi s t p).ker ≤ (z.powY t p .canon e).range

  lo_ker_layer {s t p k w} :
    z.Pairing s t p k →
    w ≤ s → w.I = s.I →
    (z.lo s t p).ker ⊓ (z.resY s w p .canon).ker ≤
      (z.Y s p .canon).rollIm (z.G.res ((t.t - (s.t - w.t)) * p.log / t.b))

  focus_comm {s t p k r u} :
    z.Pairing s t p k →
    r ≤ s → u ≤ t → z.Pairing r u p k →
    (z.focus s t r u p).comp (z.lo s t p) = (z.lo r u p).comp (z.resY s r p .canon) ∧
    (z.focus s t r u p).comp (z.hi s t p) = (z.hi r u p).comp (z.resY t u p .canon)

  beam_comm {s t p k A B} :
    z.Pairing s t p k →
    z.OkLocal A → z.OkLocal B → z.Coherent A → z.Coherent B →
    (∀ v σ, A v σ = B v (z.k.asHigh v k σ)) →
    (z.beam s t p A B).comp (z.lo s t p) =
      (z.lo s t p).comp (z.fly s p .canon .canon A) ∧
    (z.beam s t p A B).comp (z.hi s t p) =
      (z.hi s t p).comp (z.fly t p .canon .canon B)

namespace Plates
export LensPage (lo_surj hi_surj dim_Lens_mass lo_ey ey_joint le_lo_ker lo_ker_le le_hi_ker
  hi_ker_le lo_ker_layer focus_comm beam_comm)
end Plates

end OAI.NumberTheory.RankCircuits.Square
