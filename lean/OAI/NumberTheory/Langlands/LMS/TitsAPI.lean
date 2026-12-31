module

public import OAI.NumberTheory.Langlands.LMS.GradingDefs
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Metric system at infinity

On a complete LMS, the spaces of geodesic directions (rays with arbitrary
speeds), in the asymptotic metric, form another complete LMS, in fact
dilational. Evaluation at time one is a solar map. Lattice operations and
grading are computed asymptotically.

See P1 realization Q (Rays).
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.LMS

universe u

structure TitsSystem {C : Ac} [Tensor C] [Rows C] (S : LMS C) where
  space : LMS C
  [cone : space.Cone]
  solar : space.Solar S
  iso {A} : space A ≃ᵢ Tits (S A)
  iso_zero (A) : iso (0 : space A) = 0
  eval {A} (x : space A) (t : ℝ) : solar (dilate t x) = (iso x).ray 0 t
  sup {A} (x y : space A) :
    Tendsto (fun t =>
      dist ((iso (x ⊔ y)).ray 0 t) ((iso x).ray 0 t ⊔ (iso y).ray 0 t) / t)
      atTop (𝓝 0)
  inf {A} (x y : space A) :
    Tendsto (fun t =>
      dist ((iso (x ⊓ y)).ray 0 t) ((iso x).ray 0 t ⊓ (iso y).ray 0 t) / t)
      atTop (𝓝 0)
  proj {A B} (h : Row.Same A B) (z : space h.sum) :
    Tendsto (fun t =>
      dist ((iso (space.proj h z)).ray 0 t) (S.proj h ((iso z).ray 0 t)) / t)
      atTop (𝓝 0)
  rest {A B} (h : Row.Same A B) (z : space h.sum) :
    Tendsto (fun t =>
      dist ((iso (space.rest h z)).ray 0 t) (S.rest h ((iso z).ray 0 t)) / t)
      atTop (𝓝 0)
  pure : S.Pure → space.Pure

attribute [instance] TitsSystem.cone

class TitsTheory : Prop where
  exists_tits {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C) :
    Nonempty S.TitsSystem

end OAI.NumberTheory.Langlands.LMS
