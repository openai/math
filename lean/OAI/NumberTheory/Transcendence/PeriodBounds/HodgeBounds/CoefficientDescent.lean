module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LayoutData
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Descended LoopData, coefficient certificate

*Arithmetic estimates* H, §11 and the cusp gates of *p-adic Schanuel*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open VolumeComparison Puiseux CompositeHeights
open scoped Alphabet BigOperators

variable [Digit] {V : Chapel} {I : Type} {b : TestBlocks V} {a : Hour V I}
    {t : Tent V} {e : ℕ+}

namespace WindingLayout.LoopData

variable {L : WindingLayout b a} (m : L.LoopData t e)

def split {K : Type} [Field K] (φ : K →+* qbar)
    {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    Air Bool K (L.label l v d) :=
  downU φ (m.u l v d)

structure Split {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
    (s : ℕ → GrowthBudget K (mesh e)) : Prop where
  up {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    upU φ (m.split φ l v d) = m.u l v d
  det {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    (m.split φ l v d).val.det = 1
  price {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    (s d).Carries (m.split φ l v d)
  silent (h : V.sheet = none) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) (x y) :
    Silent true ((m.split φ l v d).val x y) ∧ Silent true ((m.split φ l v d)⁻¹.val x y)

end WindingLayout.LoopData

/-- One budget for a family of gates, slope control. Extra local bound on
a chosen list of rational places (usually unlocked when b is fixed).
`N` uniform; `W` offset. -/
structure Tariff (a : Hour V I) (t : Tent V)
    {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
    (s : ℕ → GrowthBudget K (mesh e))
    (N : ℕ) (budget : ℝ) (fixed : Finset (Option Nat.Primes)) : Prop where
  root : ∃ ζ : K, IsPrimitiveRoot ζ e.val
  pole : ∃ W : ℕ, ∀ d, (s d).m = pin e (N * d + W)
  b_eq (d) : (s d).b = (s 0).b
  h_eq (d) : (s d).h = (s 0).h
  same (v) (σ τ : K →+* Arith.completedAt v) (h : ∀ x, ‖σ x‖ = ‖τ x‖) :
    (s 0).b v σ = (s 0).b v τ ∧ (s 0).h v σ = (s 0).h v τ
  scalar (v σ) : (s 0).h v σ true = (s 0).h v σ false
  sum (j) : ∑' v, (𝔼 σ, (s 0).h v σ j) ≤ N * budget
  arch {i : I} (p : a.Choice i) (hp : a.TunedIn p t.g) (j) :
    (s 0).h none (p.σ.comp φ) j ≤ N
  fixed_rate (v) (hv : v ∈ fixed) (σ j) : (s 0).h v σ j ≤ N * budget

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
