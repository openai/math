module

public import OAI.Yamabe.Continuation.EvaluatedProbes
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.ResolventProbe

open Manifolds Monopole

venue X (Rn 4)

/-- The regularity and resolvent hypotheses for probe saturation at one configuration. -/
structure SaturationHypotheses (P : Bundle X SO4) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (c : Configuration X) : Prop where
  hB : B.Regular ⊤
  hg : q.metric.SmoothMetric ⊤
  hA : B.SmoothConnection 1 (q.conn c.A)
  eval_c2 (s : IteratedProbe P) : (uBundle B).SmoothSection 2 (s.eval q B c)
  eval_helm (s : IteratedProbe P) :
    Helmholtz (uBundle B) q.metric (uConn q c) s.scale (s.eval q B c) =
      fun x => s.rhs x (input q B c x, s.tail.eval q B c x)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise span of all iterated probe evaluations after a projection. -/
def projSpan (P : Bundle X SO4) (q : Equation X) (B : Bundle X SpinGaugeGroup) (c : Configuration X)
    (π : AuxiliaryFiber →L[ℝ] V) (x : X) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun s : IteratedProbe P => π (s.eval q B c x))

/-- Conclusions of saturation for one intertwiner. -/
structure SaturationConclusion (P : Bundle X SO4) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (c : Configuration X)
    (σ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (π : AuxiliaryFiber →L[ℝ] V) : Prop where
  regular (s : IteratedProbe P) :
    (B.push σ).SmoothSection 2 (fun x => π (s.eval q B c x))
  rank_eq (x y : X) :
    Module.finrank ℝ (projSpan P q B c π x) = Module.finrank ℝ (projSpan P q B c π y)
  start_zero {x : X} (h : projSpan P q B c π x = ⊥) (f : InitialSource P) (y : X) :
    π (f.f y (input q B c y)) = 0

end Yamabe.Continuation.ResolventProbe

end

end

end OAI
