module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chant
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Oven
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef.Banquet

/-!
# Cooking for a buffet near a fixed palette

Static tensions preheated once. Late calibration conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry

open Wall Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S} (p : Pantry A)

abbrev Loaded (o : Oven p.I) := o.Loaded p.w p.P (Fin (portions S.dim))

structure Range (o : Oven p.I) (b : Buffet) : Prop extends b.Good where
  dim : b.n = S.dim
  chunks : b.N = portions S.dim
  cost : b.Z = o.Z
  tip : b.hot = o.hot
  cash : Till.Cash b.q
  wage : Till.Cash b.B
  low : b.τ * b.cap * b.B * p.r.boost ≤ 1
  short : b.τ * (b.N*b.W) ≤ 1

variable {p} {f : Flare p.I}

structure Tuned (o : Oven p.I) (b : Buffet) (m : p.V → ℝ)
    (u : ℝ) (a : Chef p.w f (Fin (portions S.dim))) : Prop where
  mix : a.mix = m
  height : a.u = u
  money : a.B = b.B
  near : a.k.P = p.P
  heat : o.Bakes a.m
  depth : f.D = b.D
  width : f.w = b.q⁻¹

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry
