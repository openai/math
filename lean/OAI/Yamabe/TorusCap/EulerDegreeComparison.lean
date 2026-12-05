module

public import OAI.Yamabe.TorusCap.EulerProblem
public import OAI.Yamabe.Degree.AbsoluteCount
public import OAI.Yamabe.TorusCap.EulerComparisonPartial
import OAI.Yamabe.TorusCap.EulerComparisonIdentities

namespace OAI

/-!
The Euler law for a pair of gauge problems. For a local degree,
the count after flagging is the count before flagging times
the Euler number of an associated bundle on H\G.

Compare the flag-Gysin step at walls in the manuscript.
-/
set_option autoImplicit false

public section

namespace Yamabe.TorusCap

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
    {f : X → Y} {r : X → V} {A : Set X} {i : ℤ}

namespace PartialFixing

variable {p : Lie G →L[ℝ] V}

theorem global_fix (d : PartialFixing η p a σ r) (hf : FredholmEquation a b f i) :
    FredholmEquation (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) i :=
  EulerComparison.global_fix d hf

theorem positive_iff (d : PartialFixing η p a σ r) (hf : FredholmEquation a b f i) (h : H) :
    PreservesOrientation (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) h ↔
    PreservesOrientation a b f (η h) :=
  EulerComparison.positive_iff d hf h

/-- If r picks each orbit uniquely and its derivative is compatible
with p (nonsingular on gauge quotient along the segment),
then the counts agree. -/
theorem absDegree?_eq {K K' : Set X}
    (d : PartialFixing η p a σ r) (hf : FredholmEquation a b f i)
    (down : IsolatedLocus a f K) (up : IsolatedLocus (a.pull η) (fun x => (f x, r x)) K')
    (sub : K' ⊆ K)
    (uniq : ∀ x ∈ K', ∀ g, a.act g x ∈ K' → ∃ h, η h = g)
    (sat : ∀ x ∈ K, ∃ g, a.act g x ∈ K')
    (gen : ∀ g, ∃ h, η h ∈ connectedComponent g)
    (seg : ∀ x ∈ K', ∀ t ∈ Set.Icc (0 : ℝ) 1,
      SplitQuot η.dLie ((1-t) • p + t • (fderiv ℝ r x ∘L a.velocity x))) :
    absDegree? (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) K' =
    absDegree? a b f K :=
  EulerComparison.absDegree?_eq d hf down up sub uniq sat gen seg

end PartialFixing

variable [FiniteDimensional ℝ V]

/-- Passing to the subgroup raises the index by dim V. -/
theorem FlagSplit.pull_flag (d : FlagSplit η V) (hf : FredholmEquation a b f i) :
    FredholmEquation (a.pull η) (b.pull η) f (i + Module.finrank ℝ V) :=
  EulerComparison.pull_flag d hf

namespace EulerProblem

variable {N : ℕ}

/-- Flagging (passing to the subgroup and adding a V-valued
equation) preserves the index. -/
theorem global_flag (d : EulerProblem η σ N) (hf : FredholmEquation a b f i)
    (req : Equivariant (a.pull η) σ r) (rsm : ContDiff ℝ ∞ r) :
    FredholmEquation (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x)) i :=
  EulerComparison.global_flag d hf req rsm

omit [FiniteDimensional ℝ V] [CompleteSpace X] [CompleteSpace V] in
theorem isCompact_flag (d : EulerProblem η σ N)
    (hc : IsCompact (a.orbitProjection '' A)) (ha : a.Stable A) :
    IsCompact ((a.pull η).orbitProjection '' A) :=
  EulerComparison.isCompact_flag d hc ha

omit [FiniteDimensional ℝ V] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace X] [CompleteSpace
    V] in
theorem isolatedLocus_with_constraint (d : EulerProblem η σ N)
    (req : Equivariant (a.pull η) σ r) (rsm : ContDiff ℝ ∞ r)
    (h : IsolatedLocus a f (zeros f A)) :
    IsolatedLocus (a.pull η) (fun x => (f x, r x))
      (zeros (fun x => (f x, r x)) A) :=
  EulerComparison.isolatedLocus_with_constraint d req rsm h

/-- The flagged count (with an arbitrary smooth equivariant
V-valued row) is N times the original count. -/
theorem absDegree?_flag (d : EulerProblem η σ N) (hf : FredholmEquation a b f i)
    (req : Equivariant (a.pull η) σ r) (rsm : ContDiff ℝ ∞ r)
    (h : IsolatedLocus a f (zeros f A)) :
    absDegree? (a.pull η) ((b.pull η).prod σ) (fun x => (f x, r x))
      (zeros (fun x => (f x, r x)) A) =
    (absDegree? a b f (zeros f A)).map (N * ·) :=
  EulerComparison.absDegree?_flag d hf req rsm h

end EulerProblem
end Yamabe.TorusCap

end

end OAI
