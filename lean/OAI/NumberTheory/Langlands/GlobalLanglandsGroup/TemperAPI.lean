module

public import OAI.NumberTheory.Langlands.StrongAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.BZTwist

/-! Theorem pu:main on comparison and temperedness; bounded ranks version. -/

@[expose] public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Local purity through rank `N`. Pair L-factors and (total) conductor
are geometric. Also exact archimedean parameter matching and injectivity. -/
structure PuOK (N : ℕ∞) : Prop where
  ramanujan : Ramanujan F N
  satake {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) (v : FinPlace F) :
    (π.loc (.finite v)).Spherical → ∀ z ∈ π.satake v, ‖z‖ = 1
  pair {n m : ℕ} [NeZero n] [NeZero m] (hn : n ≤ N) (hm : m ≤ N)
    (π : UCusp F n) (τ : UCusp F m) :
    (coeff K ι π * coeff K ι τ).euler = π.pair τ
  arch {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n)
    (v : InfinitePlace F) (P : Prolong K ι v) :
    (coeff K ι π).toParam.comp P.locInf = (π.loc (.infinite v)).archParam
  inj {n : ℕ} [NeZero n] (hn : n ≤ N) :
    Function.Injective (coeff K ι (n := n))
  standard_roots {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) (v : FinPlace F) :
    (coeff K ι π).euler.roots v =
      FiniteRS.pairRoots (.ofChar 1) (π.loc (.finite v)).toIrr

/-- Everywhere purity, no rank restriction. -/
class Pu : Prop where
  ok {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : PuOK K ι ⊤

variable [HasPicard K]

/-- The purity inference at any field and any rank bound. -/
def PuResult : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (N : ℕ∞),
    WeakCorrTo K ι N → TwistTo K ι N → PuOK K ι N

theorem PuResult.full {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K] [HasCoeff K] [HasPicard K]
    (h : PuResult K) [WeakCorr K] [TwistCorr K] : Pu K where
  ok ι := h ι ⊤ (WeakCorr.upTo ι) (TwistCorr.upTo ι)
