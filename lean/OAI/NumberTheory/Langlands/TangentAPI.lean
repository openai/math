module

public import OAI.NumberTheory.Langlands.Resid
public import OAI.Geometry.Langlands.GaussianStates.Gaussian
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.GaussianDefs
public import OAI.NumberTheory.Langlands.Tits.TPair

/-!
# Tangent law

Main theorem interface [TangentAPI] → Resid.good, giving logarithm properties,
in particular the metric speed law, the angle pairing, and the Gaussian pair law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

open _root_.MeasureTheory Filter Topology

universe u v

section
variable {X : Type u} [Lattice X] [Ranked X] [BT X] [MetricSpace X]
variable {o : X} {R : Type v} [CompleteLattice R] [Ranked R]

/-- Properties of logarithms with residue image. -/
structure Resid.Good (D : Resid o R) : Prop where
  -- Logarithms
  law (x : X) : (D.log x).law = displacement o x
  mean (x : X) : (D.log x).mean = rk x - rk o
  log_shift (x : X) (a : ℝ) :
    (D.log (shift x a)).toScore = (D.log x).addConst a
  log_interp (x : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (D.log (interp o x t)).toScore = (D.log x).scale t
  ray (ξ : Tits X) {t : ℝ} (ht : 0 ≤ t) :
    (D.log (ξ.ray o t)).toScore = (D.log (ξ.ray o 1)).scale t

  -- Contraction
  gap_le (x y : X) :
    (∫ z, max (z.1 - z.2) 0 ∂(D.log x).pairLaw (D.log y)) ≤ gap x y

  gap_inf (x y : X) :
    gap (x ⊓ y) o ≤ (∫ z, max (min z.1 z.2) 0 ∂(D.log x).pairLaw (D.log y))
  gap_sup (x y : X) :
    gap o (x ⊔ y) ≤ (∫ z, max (min (-z.1) (-z.2)) 0 ∂(D.log x).pairLaw (D.log y))
  d2_le (x y : X) : (D.log x).d2 (D.log y) ≤ dist x y

  -- Atom lower bound
  rk_image_le (w : Set.Iic o) {h : ℝ} (hh : 0 ≤ h) :
    h * rk (D.image w) ≤ gap (shift w.val h) o

  -- Tangent law
  gap_lim (x y : X) :
    Tendsto (fun t => gap (interp o x t) (interp o y t) / t) (𝓝[>] 0)
      (𝓝 (∫ z, max (z.1 - z.2) 0 ∂(D.log x).pairLaw (D.log y)))
  d2_lim (x y : X) :
    Tendsto (fun t => dist (interp o x t) (interp o y t) / t) (𝓝[>] 0)
      (𝓝 ((D.log x).d2 (D.log y)))
  first_variation (x y : X) :
    Tendsto (fun t => (dist (interp o x t) y ^ 2 - dist o y ^ 2) / t) (𝓝[>] 0)
      (𝓝 (-2 * (D.log x).pair (D.log y)))
  busemann (x : X) (ξ : Tits X) :
    Tendsto (fun t => ξ.busemann o (interp o x t) / t) (𝓝[>] 0)
      (𝓝 (-(D.log x).pair (D.log (ξ.ray o 1))))

  tpair (ξ η : Tits X) :
    (D.log (ξ.ray o 1)).pair (D.log (η.ray o 1)) = ξ.tpair η o
  gaussianPair {S : Set X} (h : GaussianStates S) (ho : o ∈ S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    GaussianPair ((D.log x).pairLaw (D.log y)) (dist o x ^ 2)
      (dist o y ^ 2) ((D.log x).pair (D.log y))

end

class TangentAPI : Prop where
  good {X : Type u} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [BT.Flat X]
    {o : X} {R : Type v} [CompleteLattice R] [Ranked R] [CutOK R]
    (D : Resid o R) : D.Good

theorem Resid.good [TangentAPI.{u, v}]
    {X : Type u} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [BT.Flat X]
    {o : X} {R : Type v} [CompleteLattice R] [Ranked R] [CutOK R]
    (D : Resid o R) : D.Good := TangentAPI.good D

end OAI.NumberTheory.Langlands
