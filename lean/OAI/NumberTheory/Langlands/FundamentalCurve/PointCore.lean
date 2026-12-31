module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Peak

/-!
# Compactness and lexicographic points

Interface `HavePointCore` for compactness of the spectrum (Paper 2, fc:orb:space, topological
assertion), and points from torsion sizes by lexicographic maximization
(fc:orb:lex; using all coherent objects as coordinates for convenience).
Actually any point of the closure that is a "peak" (cannot be dominated by a
convex combination of two other elements) works.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

namespace Point

open Set

variable {R : Arith} (l : R.C → ℝ)

/-- Ratio on a probe of positive torsion size. -/
def ratio (N X : R.C) : ℝ :=
  l (N ⊗ₒ X) / l N

/-- Range of ratios from all probes of positive torsion size. -/
def ratios : Set (R.C → ℝ) :=
  ratio l '' {N | IsTorsion N ∧ 0 < l N}

/-- Closed ratio set. -/
def ratioSet : Set (R.C → ℝ) := closure (ratios l)

theorem ratio_mem (N : R.C) [h : IsTorsion N] (hn : 0 < l N) :
    ratio l N ∈ ratioSet l :=
  subset_closure (s := ratios l) ⟨N,⟨h,hn⟩,rfl⟩

variable {l}

theorem ratioSet_subset {s : Set (R.C → ℝ)} (hc : IsClosed s)
    (h : ∀ (N : R.C) [IsTorsion N], 0 < l N → ratio l N ∈ s) :
    ratioSet l ⊆ s :=
  closure_minimal (by rintro _ ⟨N,⟨inst,hn⟩,rfl⟩; exact h N hn) hc

theorem ratioSet_eq_coord {a : R.C → ℝ} (ha : a ∈ ratioSet l)
    (X : R.C) (c : ℝ) (h : ∀ (N : R.C) [IsTorsion N], 0 < l N → ratio l N X = c) :
    a X = c :=
  ratioSet_subset (isClosed_eq (_root_.continuous_apply X) (continuous_const (y := c))) h ha

end Point

open Point

/-- Compactness of spectrum, and of the closed torsion ratio sets;
lexicographic probe theorem. -/
class HavePointCore : Prop where
  compact (R : Arith) : CompactSpace (Point R)
  compact_ratioSet {R : Arith} {l : R.C → ℝ} (hl : IsTorsionSize l) :
      IsCompact (ratioSet l)
  peak {R : Arith} {l : R.C → ℝ} (hl : IsTorsionSize l) {p : R.C → ℝ}
      (hp : IsPeak (ratioSet l) p) : ∃ x : Point R, x.coord = p

attribute [instance] HavePointCore.compact

namespace Point

variable [HavePointCore] {R : Arith} {l : R.C → ℝ}

theorem exists_ratio_peak (hl : IsTorsionSize l) (hne : (ratioSet l).Nonempty) (X : R.C) :
    ∃ x : Point R, IsPeak (ratioSet l) x.coord ∧ ∀ q ∈ ratioSet l, q X ≤ x X := by
  obtain ⟨p,hp,h⟩ := exists_peak_max (HavePointCore.compact_ratioSet hl) hne X
  obtain ⟨x,rfl⟩ := HavePointCore.peak hl hp
  exact ⟨x,hp,h⟩

/-- Ratio point large at a specified object (maximize that object first). -/
theorem exists_ratio_le (hl : IsTorsionSize l) (N : R.C) [IsTorsion N]
    (hn : 0 < l N) (X : R.C) : ∃ x : Point R, x.coord ∈ ratioSet l ∧ ratio l N X ≤ x X := by
  have h := ratio_mem l N hn
  obtain ⟨x,hp,hi⟩ := exists_ratio_peak hl ⟨_,h⟩ X
  exact ⟨x,hp.mem,hi _ h⟩

end Point

end OAI.NumberTheory.Langlands.FundamentalCurve
