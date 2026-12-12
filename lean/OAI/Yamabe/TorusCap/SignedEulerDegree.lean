module

public import OAI.Yamabe.TorusCap.EulerDegreeComparison
public import OAI.Yamabe.Degree.ComplexDegree
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.TorusCap.EulerComparisonIdentities
import OAI.Yamabe.TorusCap.EulerDegree.ComplexOrientation

/-!
Complex orientations give signed degree formulas for partial gauge fixing and the Euler
comparison.
-/

namespace OAI

public section

namespace Yamabe

open Yamabe.Gauge Yamabe.Degree Yamabe.Manifolds
open scoped ContDiff

variable {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {η : H →G G}
    {X Y V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {σ : SmoothRepresentation H V}
    {f : X → Y} {r : X → V}
    {jg : ComplexStructure (Lie G)} {jh : ComplexStructure (Lie H)}
    {jx : ComplexStructure X} {jy : ComplexStructure Y} {jv : ComplexStructure V}
    {i : ℤ}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Passing to H preserves the complex-symbol property. -/
theorem Degree.EssentiallyComplexSymbol.pull (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hi : ∀ ξ, η.dLie (jh ξ) = jg (η.dLie ξ)) :
    EssentiallyComplexSymbol (a.pull η) f jh jx jy := by
  intro x
  refine ⟨?_, (hs x).2⟩
  change EssentiallyComplexLinear ((a.pull η).velocity x) jh jx
  rw [a.pull_velocity]
  exact (hs x).1.comp (.of_comm hi)

namespace TorusCap

/-- Signed equality under partial fixing. As for the absolute
comparison; additionally both systems have complex symbols and
the short exact sequence is complex. -/
theorem PartialFixing.signedDegree_eq {p : Lie G →L[ℝ] V} {K K' : Set X}
    (d : PartialFixing η p a σ r) (hf : FredholmEquation a b f i)
    (down : IsolatedLocus a f K) (up : IsolatedLocus (a.pull η) (fun x => (f x, r x)) K')
    (sub : K' ⊆ K)
    (uniq : ∀ x ∈ K', ∀ g, a.act g x ∈ K' → ∃ h, η h = g)
    (sat : ∀ x ∈ K, ∃ g, a.act g x ∈ K')
    (gen : ∀ g, ∃ h, η h ∈ connectedComponent g)
    (seg : ∀ x ∈ K', ∀ t ∈ Set.Icc (0 : ℝ) 1,
      SplitQuot η.dLie ((1 - t) • p + t • (fderiv ℝ r x ∘L a.velocity x)))
    (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hi : ∀ ξ, η.dLie (jh ξ) = jg (η.dLie ξ))
    (hp : ∀ ξ, p (jg ξ) = jv (p ξ))
    (hu : EssentiallyComplexSymbol (a.pull η) (fun x => (f x, r x)) jh jx (jy.prod jv)) :
    complexDegree (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) K' jh jx (jy.prod jv) =
      complexDegree a b f K jg jx jy := by
  have c := EulerDegree.partial_fix d
  have law : EulerDegree.Law η p a b σ f r K K' 1 :=
    c.law up sub (EulerDegree.covers_one uniq sat)
      (fun x hx => EulerDegree.Rotate.of_segment (seg x hx) (c.res x))
  have e := d.absDegree?_eq hf down up sub uniq sat gen seg
  exact (law.signedComparison c down hs hi hp hu (by rw [e])).trans (by simp)

/-- Signed Euler law. As for the absolute comparison; additionally
the original system has a complex symbol and the short exact sequence
is complex. -/
theorem EulerProblem.signedDegree_flag [FiniteDimensional ℝ V] {N : ℕ} {A : Set X}
    (d : EulerProblem η σ N) (hf : FredholmEquation a b f i)
    (req : Equivariant (a.pull η) σ r) (rsm : ContDiff ℝ ∞ r)
    (h : IsolatedLocus a f (zeros f A))
    (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hi : ∀ ξ, η.dLie (jh ξ) = jg (η.dLie ξ))
    (hp : ∀ ξ, d.p (jg ξ) = jv (d.p ξ)) :
    complexDegree (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x))
      (zeros (fun x => (f x, r x)) A) jh jx (jy.prod jv) =
      N * complexDegree a b f (zeros f A) jg jx jy := by
  have row : EulerDegree.Row η a σ r := ⟨req, rsm⟩
  have law : EulerDegree.Law η d.p a b σ f r (zeros f A) (zeros (EulerDegree.stack f r) A) N := by
    rw [EulerDegree.zeros_stack]
    exact EulerDegree.flag_law d row
  exact law.signedComparison (EulerDegree.flag_fix d row) h hs hi hp
    ((hs.pull hi).row hf.sm rsm jv)
    (by rw [d.absDegree?_flag hf req rsm h]; simp)

end TorusCap
end Yamabe

end

end OAI
