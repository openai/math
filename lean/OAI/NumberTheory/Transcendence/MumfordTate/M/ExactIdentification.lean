module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath

/-!
# Reading the étale paths in measurement data

In this library they are fiber functor paths tested on lisse finite
sheaves via the étale site. Here are also explicit credentials
identifying them in elementary terms:

* their action on finite étale covers characterizes them, and all
  natural isomorphisms occur;
* topology: compact, actions on each cover locally constant, hence
  the profinite topology;
* analytically defined paths give actual analytic continuation;
* map to Galois: the action on constant covers.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open AlgebraicGeometry Curves MeasureET ArithKit

variable (B : L.Base) [EtaleAnFacts]

structure Identification : Prop where
  compact (x y : (Sp B.line.R).GeomPt) : CompactSpace (EtPath x y)
  locallyConstant (x y : (Sp B.line.R).GeomPt) (A : Cover B.line) :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A))
  paths (x y : (Sp B.line.R).GeomPt)
    (t : ∀ A : Cover B.line, Sol x.rv A ≃ Sol y.rv A)
    (natural : ∀ {A D : Cover B.line} (f : A →ₐ[B.line.R] D) (s : Sol x.rv D),
      t A (s.comp f) = (t D s).comp f) :
    ∃! g : EtPath x y, ∀ A : Cover B.line, g.trSol = t A
  continuation (A : Cover B.line) {x y : B.plane} (p : Path x y)
    (s : B.Fiber A x) (t : B.Fiber A y) :
    B.Along A p s t ↔
      (anPath B (.mk p)).trSol (((cx B x).fiber A).symm s) =
        ((cx B y).fiber A).symm t
  constants (g : Γ B) (A : Cover B.line) (s : Sol (point B).rv A)
    {K : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] [Algebra.Etale ℚ K]
    (f : K →ₐ[ℚ] A) (b : K) :
    g.trSol s (f b) = gal B g (s (f b))

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
