module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleChart


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

/-- An algebraic arc neighborhood over a base. The parameter is `tip`;
the zero section `sect` comes with a pointed lift to markings.
Both bases are smooth geometrically integral over the same number field
(both inclusions are part of the passes). -/
structure PointedArc (H : Hall) where
  J : Hall
  base : Pass J H
  sect : Pass H J
  tip : J.A
  base_pted : base.Pointed
  sect_pted : sect.Pointed
  comp : base.comp sect = .id _
  cut : sect.ψ tip = 0
  et : (Polynomial.eval₂RingHom base.ψ tip).Etale

/-- Underlying sheet: move the sprig parameter, leaving the base fixed. -/
def PointedArc.sheet {H : Hall} (S : PointedArc H) : Sheet S.J.A where
  R := H.A
  ψ := Polynomial.eval₂RingHom S.base.ψ S.tip
  et := S.et

/-- A refinement between such arcs over a base refinement `f`. -/
structure PointedArc.Amplifies {H H' : Hall} (S : PointedArc H) (S' : PointedArc H') (f : Pass H' H) where
  g : Pass S'.J S.J
  base : S.base.comp g = f.comp S'.base
  sect : g.comp S'.sect = S.sect.comp f
  tip : g.ψ S.tip = S'.tip

/-- Étale parameter coordinates over some base, for lifting arcs through a chosen point. -/
structure Patch (σ : Type) {J H : Hall} (f : Hom J H) where
  coord : σ → J.A
  et : (MvPolynomial.eval₂Hom f.ψ coord).Etale

/-- Marked fiber in a patch (we'll use only the germ at `y`). -/
def Patch.fiber {σ : Type} {J H : Hall} {f : Hom J H} (_ : Patch σ f) (y : J.Mark) : Set J.Mark :=
  {z | f.pt (J.loc z) = f.pt (J.loc y)}

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
