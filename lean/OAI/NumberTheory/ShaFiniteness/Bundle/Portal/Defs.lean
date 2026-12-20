module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Frame
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Prod
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Prod

/-!
# Certificates of relaxation

Given source bundles A and target bundle a, with links for the underlying
stages and towers, a `Pass` certifies the transfer of lattices and reductions
and the degree relaxation property. In particular it includes a real
bias, the normalization constant accounting for loss of degree concentrated
on sets shrinking to zero length.

We also consider certificates for a pair of families: then we ask additionally
for the transfer and relaxation property on their product. We use this
to relate arrows (control of pole budgets and synchronization). We won't
need triples or higher compatibility.

The portal constructs target bundles with these certificates; they can also
be propagated through bounded finite-place modifications.
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

/-- Certificate of relaxation for a single link. -/
structure PortalFrame.Pass {R : WC wt} (P : PortalFrame s W R.C R.motion)
    (A : BundleFam W) (a : R.Bundle)
    (c : P.cold.Link A.obj a.obj)
    (h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v))
    extends P.Ready A a.face c h where
  bias : ℝ
  relax : Relax (A.Cap c) a.deg bias

namespace PortalFrame.Pass
variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

/-- Certificate that a pair of passes works also on products. -/
abbrev Pair (_ : P.Pass A a c h) (_ : P.Pass B b d k) :=
  P.Pass (A.prod B) (a.prod b) (c.prod d) (fun v => (h v).prod (k v))

end PortalFrame.Pass

/-- The portal creates compatible target bundles, on prescribed faces. -/
structure WCPortal (s : ScoreScale I) (W : I → WC wt) (R : WC wt)
    extends frame : PortalFrame s W R.C R.motion where
  coat {A F c h} (e : frame.Ready A F c h) : R.Coat F
  pass {A F c h} (e : frame.Ready A F c h) :
    frame.Pass A (coat e).bundle c h
  pair {A B F G c h d k} (e : frame.Ready A F c h) (f : frame.Ready B G d k) :
    (pass e).Pair (pass f)

end OAI.NumberTheory.ShaFiniteness
