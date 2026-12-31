module

public import OAI.NumberTheory.Langlands.Rack.Transfer
public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Consequences of transfer

Comparison with shifts yields metric contractions even with weights.
This gives short ways of transferring segments and rays.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack

universe u v

variable {Ω : Type v} {J : JensenTest Ω} {X : Type u}
  [Lattice X] [Ranked X] [BT X] [MetricSpace X]

namespace Transfer

lemma mono (T : Transfer J X) {x y} (bx : HasBound x) (by' : HasBound y)
    (h : ∀ s, x s ≤ y s) : T x ≤ T y := by
  apply gap_nonpos.mp
  refine (T.gap_le bx by').trans_eq ?_
  rw [J.source.congr (fun s ↦ gap_eq_zero.mpr (h s)), Mean.const]

/-- Metric consequences. -/
structure Law (T : Transfer J X) : Prop where
  /-- Unscaled contraction. -/
  dist_sq_le {x y} (bx : HasBound x) (by' : HasBound y) :
    dist (T x) (T y) ^ 2 ≤ J.source (fun s ↦ dist (x s) (y s) ^ 2)
  /-- Scaled contraction with amplitude `τ`. Where amplitude vanishes,
  points must coincide and `0/0 = 0`. -/
  dist_sq_weighted {x y} (bx : HasBound x) (by' : HasBound y)
      {τ} (hτ : J.Scale τ) {C} (h : ∀ s, dist (x s) (y s) ≤ C * τ s) :
    dist (T x) (T y) ^ 2 ≤ τ J.center * J.source (fun s ↦ dist (x s) (y s) ^ 2 / τ s)
  /-- Contraction when distances have a harmonic majorant. -/
  dist_le {x y} (bx : HasBound x) (by' : HasBound y)
      {d} (hd : d ∈ J.h) (h : ∀ s, dist (x s) (y s) ≤ d s) :
    dist (T x) (T y) ≤ d J.center
  /-- Traveling along segments. -/
  map_segment {x y z} (bx : HasBound x) (by' : HasBound y)
      (hx : T x = x J.center) (hy : T y = y J.center)
      (h : ∀ s, dist (x s) (z s) + dist (z s) (y s) = dist (x s) (y s))
      (hxz : (fun s ↦ dist (x s) (z s)) ∈ J.h)
      (hzy : (fun s ↦ dist (z s) (y s)) ∈ J.h) :
    T z = z J.center
  /-- Heating with equality of Busemann means. -/
  map_ray (ξ : Ω → Tits X) {d} (speed : ∀ s, dist (ξ s) 0 = d)
      {o x} (bo : HasBound o) (bx : HasBound x)
      (ho : ∀ t, 0 ≤ t → T (fun s ↦ (ξ s).ray (o s) t) =
        (ξ J.center).ray (o J.center) t)
      (hx : T x = x J.center)
      (hb : J.source (fun s ↦ (ξ s).busemann (o s) (x s)) =
        (ξ J.center).busemann (o J.center) (x J.center))
      (t : ℝ) :
    T (fun s ↦ (ξ s).ray (x s) t) = (ξ J.center).ray (x J.center) t
  /-- Heating, quantitative scaled version. -/
  heat_estimate {τ} (hτ : J.Scale τ)
      (ξ : Ω → Tits X) {d} (speed : ∀ s, dist (ξ s) 0 = d)
      {o x} (bo : HasBound o) {C} (bx : ∀ s, dist (x s) (o s) ≤ C * τ s)
      (ho : ∀ t, 0 ≤ t → T (fun s ↦ (ξ s).ray (o s) (t * τ s)) =
        (ξ J.center).ray (o J.center) (t * τ J.center))
      (hx : T x = x J.center)
      {t} (ht : 0 ≤ t) :
    dist (T (fun s ↦ (ξ s).ray (x s) (t * τ s)))
        ((ξ J.center).ray (x J.center) (t * τ J.center)) ^ 2 ≤
      2 * (t * τ J.center) * (J.source (fun s ↦ (ξ s).busemann (o s) (x s)) -
        (ξ J.center).busemann (o J.center) (x J.center))

end Transfer

class TransferAPI : Prop where
  result {Ω : Type v} {J : JensenTest Ω} {X : Type u}
      [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [CAT0 X]
      (T : Transfer J X) : T.Law

lemma Transfer.law [BTMetric X] [CAT0 X] [TransferAPI.{u, v}]
    (T : Transfer J X) : T.Law := TransferAPI.result T

end OAI.NumberTheory.Langlands.Rack
