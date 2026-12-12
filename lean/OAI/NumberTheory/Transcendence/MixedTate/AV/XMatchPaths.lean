module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XMatch
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XClasses

/-!
# Geometric identification of realizations (backing)

Between Deligne frames (for 1-motives and for AVs) and
geometric frames for cell homology, match
* Betti by singular classes of paths (log increment, and
  marker-boundary vector for relative homology);
* de Rham by pull to the vector extension, carrying
  frame covectors to invariant differential classes.

The matching induces the *same* realization (comparison
system, including Hodge datum). It covers all frames on
both sides.

`FrameMatching`: precise statement; paths via
`AGp.pathLog`, which is parametrized by `ExpTheory`
(the latter proved separately).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open AGp Cell
open scoped TensorProduct

local notation "σ" => algebraMap qbar ℂ

section
variable [ExpTheory] {n : Type} [DecidableEq n] [Fintype n]

/-- Matching a Deligne frame for a 1-motive. -/
structure OneMotive.Frame.Matches {M : OneMotive qbar} (f : M.Frame n)
    (r : M.cell.Frames σ 1 n) : Prop where
  path (i : n) {a b} (γ : Path (M.labels.an M.u qbarPt a) (M.labels.an M.u qbarPt b)) :
    Betti.relValue _ γ (M.labels.pairAn M.u qbarPt ℚ 1 (r.b i)) =
    f.B (1 ⊗ₜ M.labels.lam M.u qbarPt γ) i
  bijective : Function.Bijective (pullD 1 f.E.cellMap)
  pull (i : n) :
    pullD 1 f.E.cellMap (r.d i) =
      f.E.total.invariantRelD (SFT.markMap f.E.markers) (f.D.dualBasis i)
  model : f.Model r.hsys.dual

/-- Matching a Deligne frame for an abelian variety. -/
structure AGp.Frame.Matches {A : AGp (Sp qbar)} (f : A.Frame n)
    (r : (single A.alg).Frames σ 1 n) : Prop where
  loop (i : n) {x : A.pt qbarPt} (γ : Path x x) :
    Betti.loopValue γ (A.singlePt qbarPt ℚ 1 (r.b i)) =
    f.mark.rat.symm (A.incQ qbarPt (loopLog γ)) i
  bijective : Function.Bijective (pullD 1 (singleMap f.E.p.alg))
  pull (i : n) :
    pullD 1 (singleMap f.E.p.alg) (r.d i) =
      f.E.total.invariantD (f.D.dualBasis i)
  model : f.Model r.hsys.dual

end

structure FrameMatching : Prop where
  one [ExpTheory] {n : Type} [DecidableEq n] [Fintype n] (M : OneMotive qbar) :
    (∀ f : M.Frame n, ∃ r, f.Matches r) ∧
    (∀ r, ∃ f : M.Frame n, f.Matches r)
  av [ExpTheory] {n : Type} [DecidableEq n] [Fintype n]
    {A : AGp (Sp qbar)} (ha : A.AbVar) :
    (∀ f : A.Frame n, ∃ r, f.Matches r) ∧
    (∀ r, ∃ f : A.Frame n, f.Matches r)

end OAI.NumberTheory.Transcendence
