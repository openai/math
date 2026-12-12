module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.OpMatrix
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.Groups.RSys.EquationDefs

/-!
# Genericity for abelian André motives

`AbelianComparison` is cor:motivated. We use the concrete system
model of the category. See the identification results for why this
presents exactly André motives, with motivated correspondence
morphisms (and not just, e.g., propagating the result for Hodge
tensors without proving motivatedness).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Cell Betti Groups

/-- Coordinates for a homogeneous piece. In particular a Betti
basis and its complexification. -/
structure Frame (X : SP) (i : ℤ) (n : Type) where
  pair : (single X.alg).Frames (algebraMap qbar ℂ) i n
  c : Basis n ℂ (X.H ℂ i)
  bc (a : n) : c a =
    extendH ℚ ℂ _ i (singleB SP.qc ℚ i X.alg (pair.b a))

abbrev ASys (n : Type) [DecidableEq n] [Fintype n] := RSys qbar Op n

/-- ℚ(1). -/
def aTate : ASys Unit where
  P := gl1.symm tatePeriodUnit
  T g := gl1.symm g.chi

variable {X : SP} {i : ℤ} {n : Type}

def Frame.basis (r : Frame X i n) : Basis n ℚ (X.H ℚ i) :=
  r.pair.b.map (singleB SP.qc ℚ i X.alg)

variable [DecidableEq n] [Fintype n]

/-- h^i(X), with comparison from geometric de Rham theory.
Additional operators will pin down morphisms. -/
def Frame.plain (r : Frame X i n) : ASys n where
  P := r.pair.period
  T g := g.gl X r.c

/-- h^i(X)(j). -/
def Frame.piece (r : Frame X i n) (j : ℤ) : ASys n :=
  r.plain.tateTwist aTate j

def Atom : RSys.Pred qbar Op :=
  fun n _ _ M => ∃ X i, ∃ (r : Frame X i n), ∃ j, M = r.piece j

def AbelianAtom : RSys.Pred qbar Op :=
  fun n _ _ M =>
    ∃ (A : AGp (Sp qbar)) (av : A.AbVar),
    ∃ i, ∃ (r : Frame (SP.av av) i n), ∃ j, M = r.piece j

/-- Objects of the category of André motives over the algebraic numbers.

As throughout the systems formalism, use all frames; morphisms
are matrices satisfying `IsHom`. `Motive` is closed under finite
sums, tensor products, duals and subquotients. -/
def Motive : RSys.Pred qbar Op := RSys.Pred.Generate Atom

/-- As above, generating with the graded pieces of abelian varieties
(we allow all Tate twists). -/
def AbelianMotive : RSys.Pred qbar Op := RSys.Pred.Generate AbelianAtom

/-- Complex points of the locus defined by motivated tensors on M:
invertible matrices transporting each rational Betti categorical
tensor (map from the unit object in André motives) to its de Rham
counterpart. -/
def solutionSet (M : ASys n) :=
  tensorSolutions M.P (fun e => (M.eval e).IsInvariant)

/-- Comparison is generic in the motivated torsor.
Includes equality with the systems' group-coset description. -/
def AbelianComparison : Prop :=
  (∀ {n : Type} [DecidableEq n] [Fintype n] (M : ASys n),
    Motive M → solutionSet M = M.torsor) ∧
  (∀ {n : Type} [DecidableEq n] [Fintype n] (M : ASys n),
    AbelianMotive M → zClosureOver qbar {M.P} = solutionSet M)


open Matrix in
/-- Frame availability and comparison semantics. -/
class FrameFacts : Prop where
  exists_frame (X : SP) (i : ℤ) : ∃ d, Nonempty (Frame X i (Fin d))
  extend {X : SP} {i : ℤ} {n : Type}
      (r : (single X.alg).Frames (algebraMap qbar ℂ) i n) :
    ∃ s : Frame X i n, s.pair = r
  reads {X : SP} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : Frame X i n) (v : n → ℂ) :
    singleB SP.qc ℂ i X.alg
      (r.pair.D (r.plain.P.val *ᵥ v)) =
        ∑ a, v a • r.c a
end OAI.NumberTheory.Transcendence.MixedTate.Andre
