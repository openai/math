/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.HitCost
public import OAI.NumberTheory.RankCircuits.Lens.Product
public import OAI.NumberTheory.RankCircuits.HX.BarProduct
public import OAI.NumberTheory.RankCircuits.Rectangle.LensOn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
variable {Y Z : z.H.Obj}

/-- Low projection profile. -/
structure LowProjection (s t : Slot) (p : HPrime) (k : ℕˢ)
    (E : RadialView Y) (q : Y ⟶ₕ Z) : Prop where
  pairing : z.Pairing s t p k
  slice : q.comp (E.slice s.a s.b) = q
  upper : Y.rollIm (z.G.res (hitDepth s t p)) ≤ q.ker
  lower : (E.slice s.a s.b).image q.ker ≤ Y.rollIm (z.G.res (hitDepth' s t p))

/-- High projection profile. -/
structure HighProjection (s t : Slot) (p : HPrime) (k : ℕˢ)
    (E : RadialView Y) (f : ℕˢ → Y ⟶ₕ Y) (q : Y ⟶ₕ Z) : Prop where
  pairing : z.Pairing s t p k
  slice : q.comp (E.slice t.a t.b) = q
  upper {i : ℕˢ} : hitCost s t p k ≤ₐ[z.sharp.v] z.fare p i →
    (f i).range ≤ q.ker
  lower {i : ℕˢ} : z.fare p i ≤ₐ[z.sharp.v] hitCost' s t p k →
    (E.slice t.a t.b).image q.ker ≤ (f i).range

section
variable {z} {s t : Slot} {p : HPrime} {k : ℕˢ}
variable {E : RadialView Y} {f : ℕˢ → Y ⟶ₕ Y} {q : Y ⟶ₕ Z}
variable {Y' Z' : z.H.Obj} {E' : RadialView Y'} {f' : ℕˢ → Y' ⟶ₕ Y'} {q' : Y' ⟶ₕ Z'}

theorem LowProjection.prod (a : z.LowProjection s t p k E q)
    (b : z.LowProjection s t p k E' q') :
    z.LowProjection s t p k (E.prod E') (q.prod q') where
  pairing := a.pairing
  slice := by rw [Product.slice_prod,Product.comp_prod,a.slice,b.slice]
  upper := by rw [Product.ker_prod,Obj.rollIm_prod]; exact Product.mono a.upper b.upper
  lower := by
    rw [Product.ker_prod,Product.slice_prod,Product.image_prod,Obj.rollIm_prod]
    exact Product.mono a.lower b.lower

theorem HighProjection.prod (a : z.HighProjection s t p k E f q)
    (b : z.HighProjection s t p k E' f' q') :
    z.HighProjection s t p k (E.prod E') (fun i => (f i).prod (f' i)) (q.prod q') where
  pairing := a.pairing
  slice := by rw [Product.slice_prod,Product.comp_prod,a.slice,b.slice]
  upper ge := by
    rw [Product.ker_prod,Product.range_prod]
    exact Product.mono (a.upper ge) (b.upper ge)
  lower le := by
    rw [Product.ker_prod,Product.slice_prod,Product.image_prod,Product.range_prod]
    exact Product.mono (a.lower le) (b.lower le)

end

variable {s t L H : Slot} {p : HPrime} {k : ℕˢ}

theorem lowProjection (h : z.Pairing s t p k) (live : z.Live L) (r : s.RadSub L) :
    z.LowProjection s t p k (z.radY L p .canon) (z.loOn s t L p) where
  pairing := h
  slice := z.loOn_slice h live r.le
  upper := z.le_loOn_ker h L
  lower := z.slice_loOn_ker_le h live r.le r.t

theorem highProjection (h : z.Pairing s t p k) (live : z.Live H) (r : t.RadSub H) :
    z.HighProjection s t p k (z.radY H p .canon) (z.powY H p .canon) (z.hiOn s t H p) where
  pairing := h
  slice := z.hiOn_slice h live r.le
  upper ge := z.le_hiOn_ker h live r.le ge
  lower le := z.slice_hiOn_ker_le h live r.le r.t le

namespace Pairing
variable {z}

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Pairing.loOn_self (h : z.Pairing s t p k) : z.loOn s t s p = z.lo s t p := by
  rw [loOn,z.resY_self h.low h.has z.valid_canon,Hom.comp_id]

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Pairing.hiOn_self (h : z.Pairing s t p k) : z.hiOn s t t p = z.hi s t p := by
  rw [hiOn,z.resY_self h.high h.has z.valid_canon,Hom.comp_id]

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Pairing.lowProjection (h : z.Pairing s t p k) :
    z.LowProjection s t p k (z.radY s p .canon) (z.lo s t p) := by
  rw [← h.loOn_self]
  exact z.lowProjection h h.low (.refl _)

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Pairing.highProjection (h : z.Pairing s t p k) :
    z.HighProjection s t p k (z.radY t p .canon) (z.powY t p .canon) (z.hi s t p) := by
  rw [← h.hiOn_self]
  exact z.highProjection h h.high (.refl _)

end Pairing
end Station
end OAI.NumberTheory.RankCircuits.Square
