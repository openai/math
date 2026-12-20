module

public import OAI.NumberTheory.ShaAV.Metric.API

/-!
# Translation scalar interface

Pulling sections back under a translation is not exactly degree-preserving.
We include one compensating linear factor to absorb the discrepancy of line
bundles, at a cost of just one additional degree. In these coordinates one
also needs a scalar; we use `shift`, induced by the parallelogram isomorphism.
This package includes its exact metric behavior and the joint bidegree statement.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC

namespace SAV

/-- Frame scalar for
H(x)^(m+1) H(y)^(m(m+1)) / (H(x+y)^m H(x-m y)), where H is O(1). -/
@[expose] def AV.shift (X : AV) (m : ℕ) (x y : X) : ℂ :=
  match m with
  | 0 => 1
  | 1 => X.para x y
  | k + 2 => X.shift (k+1) x y ^ 2 / X.shift k x y *
      X.para (x - (k+1) • y) y

class ShiftLaw : Prop where
  ne (X : AV) [X.Standard] (m : ℕ) (x y : X) : X.shift m x y ≠ 0
  equivariant (X : AV) [X.Standard] {g : AutC} (hg : X.Stable g) (m : ℕ) (x y : X) :
    X.shift m (X.act g x) (X.act g y) = g (X.shift m x y)
  isometry (X : AV) [X.Standard] [X.Algebraic] (w : World) (m : ℕ) (x y : X) :
    w.v (X.shift m x y) * X.weight w x ^ (m+1) * X.weight w y ^ (m*(m+1)) =
      X.weight w (x+y) ^ m * X.weight w (x - m • y)
  left (X : AV) [X.Standard] {m : ℕ} {f h} (hf : f ∈ X.forms m) (hh : h ∈ X.forms 1) (y : X) :
    (fun x => X.shift m x y * f (x+y) * h (x - m • y)) ∈ X.forms (m+1)
  right (X : AV) [X.Standard] {m : ℕ} {f h} (hf : f ∈ X.forms m) (hh : h ∈ X.forms 1) (x : X) :
    (fun y => X.shift m x y * f (x+y) * h (x - m • y)) ∈ X.forms (m*(m+1))
  split (X : AV) [X.Standard] {m : ℕ} {f h} (hf : f ∈ X.forms m) (hh : h ∈ X.forms 1) :
    (fun p : X × X => X.shift m p.1 p.2 * f (p.1+p.2) * h (p.1 - m • p.2)) ∈
      Submodule.span ℂ {g | ∃ s ∈ X.forms (m+1), ∃ t ∈ X.forms (m*(m+1)),
        g = fun p => s p.1 * t p.2}

end SAV
