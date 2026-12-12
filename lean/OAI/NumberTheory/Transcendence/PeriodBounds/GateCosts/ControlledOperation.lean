module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitCosts

/-!
# Shape of the controlled operation

*p-adic Schanuel*: label dependence via conjugations.
Expose the commutator pattern in our *Arithmetic estimates* bit method, in addition to
the word-length bound.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel ComplexGL Shear

/-- A commutator patch. -/
structure Stitch where
  p : OffDiagonal
  q : OffDiagonal
  b : Bit

def stitch (s : Stitch) (η c d : ℝ) : ComplexGL PairIndex :=
  let twist z :=
    let g := backTick s.b z
    g * additive s.p.ne (η : ℂ) * g⁻¹
  let a := twist c * twist d
  let b := additive s.q.ne (η : ℂ)
  a * b * a⁻¹ * b⁻¹

structure Stitching : Prop where
  knit {Λ : Type} {k a : ℝ} {c d : Λ → ℝ} {f : Λ → ℂ} (s : Split (Real.exp (-a*k)) c d f)
    {i j} (h : i ≠ j) :
    ∃ r t u v, ∀ x,
      let g e := stitch e (Real.exp (-(a/2)*k)) (c x) (d x)
      aim (additive h (f x)) = (g r * g t) * (g u * g v)
  inverse (z) : backTick 1 z = (backTick 0 z)⁻¹

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
