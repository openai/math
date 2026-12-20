module

public import OAI.NumberTheory.ShaAV.SF.Jets.Arena
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Archimedean tests: matrix interface

Adapted after `ShaFiniteness.Jets.ArchKit` in arbitrary dimension.
We use the **cleared** test matrices directly. Thus the matrices
are integral; in particular the activation uses formal tests with
tiny-width integrality losses without needing to invert a denominator.
Comparisons with switches absorb scalar factors in the harmless left
or right factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits

abbrev PadV (dim j : ℕ) := Fin (j^(dim+1)) × Fin j

abbrev CoordV (u : ParamV) (d j : ℕ) := u.Grid d × PadV u.dim j

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
/-- Localized up to rank and tiny error. Used for locations after applying
the chosen ambient complex embedding. The labels for input and output points
can differ when the translation `t` is nonzero. -/
def LocalizesV (B : ArenaV u K) {d : ℕ} {ι : Type} [Fintype ι]
    (point : ι → u.Grid d) (t : Xtor u.dim)
    (ε τ R : ℝ) (M : Matrix ι ι K) : Prop :=
  ∀ e : Arch K,
    ∃ src dst : u.Grid d → u.Grid u.D,
      (t = 0 → src = dst) ∧
      (∀ g : u.Grid d, dist (B.lens e g.val) (src g : Xtor u.dim) ≤ R) ∧
      (∀ g : u.Grid d, dist (B.lens e (g.val + t)) (dst g : Xtor u.dim) ≤ R) ∧
      ∃ F : Matrix ι ι ℂ,
        (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
        ∀ x y,
          ‖(if dst (point x) = src (point y) then 0 else e (M x y)) - F x y‖ ≤ Real.exp (-τ)

open ParamV Filter

def formalTauV (u : ParamV) (j : ℕ) : ℝ :=
  j * (u.D:ℝ)^2 * u.L^3000 / u.P^C

/-- Properties of a torsion test. -/
structure TorGoodV (B : ArenaV u K) (d j : ℕ) [NeZero d]
    (t : u.Γ) (M : Matrix (CoordV u d j) (CoordV u d j) K) : Prop where
  rank : M.rank = Fintype.card (CoordV u d j)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (j * u.L^1000)
  loc :
    LocalizesV B Prod.fst (B.iso t) (1 / u.L^30) (j * u.L^3500) (u.L^2000 / d) M

/-- Properties of a formal test. -/
structure FormalGoodV (B : ArenaV u K) (d j k : ℕ) [NeZero d]
    (M : Matrix (CoordV u d j × Fin k) (CoordV u d j × Fin k) K) : Prop where
  rank : M.rank = Fintype.card (CoordV u d j × Fin k)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (((j : ℝ) + y.2.val - x.2.val) * u.L^2)
  tri : ∀ x y : CoordV u d j × Fin k, y.2 < x.2 → M x y = 0
  loc : (k:ℝ) ≤ formalTauV u j →
    LocalizesV B (fun x ↦ x.1.1) 0
      (1 / u.P^(160*A)) (formalTauV u j) (1 / u.P^(2000*A)) M

/-- A matrix family supporting the archimedean tests.
`tor` is for translations by torsion, `formal` is for a translation in a
formal disk. In each the input and output are indexed by the pair grid
point / jet order. In `formal` we additionally use the probe, in order
of **decreasing** series degree (`0` corresponds to the top degree). -/
structure ArchKitV (B : ArenaV u K) where
  tor (d j : ℕ) (t : u.Γ) : Matrix (CoordV u d j) (CoordV u d j) K
  formal (d j k : ℕ) (axis : Fin u.dim) :
    Matrix (CoordV u d j × Fin k) (CoordV u d j × Fin k) K
  tor_good : ∀ d [NeZero d], d ∣ u.D → d < u.D → ∀ᶠ j in atTop, (∃ n : ℕ, j = 2^n) →
    ∀ t, TorGoodV B d j t (tor d j t)
  formal_good : ∀ᶠ j in atTop, (∃ n : ℕ, j = 2^n) →
    ∀ k axis, FormalGoodV B u.D j k (formal u.D j k axis)

end OAI.NumberTheory.ShaFiniteness.Jets
