module

public import OAI.NumberTheory.ShaFiniteness.Jets.Arena
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

abbrev Coord (d j : ℕ) := Grid d × Fin j

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
/-- Localized up to rank and tiny error. Used for locations after applying
the chosen ambient complex embedding. The labels for input and output points
can differ when the translation `t` is nonzero. -/
def Localizes (E : Geo) (u : Param) {d : ℕ} {ι : Type} [Fintype ι]
    (point : ι → Grid d) (t : Pt)
    (ε τ R : ℝ) (M : Matrix ι ι K) : Prop :=
  ∀ e : AutC,
    ∃ src dst : Grid d → Grid u.D,
      (t = 0 → src = dst) ∧
      (∀ g : Grid d, dist (E.auto e g.val) (src g : Pt) ≤ R) ∧
      (∀ g : Grid d, dist (E.auto e (g.val + t)) (dst g : Pt) ≤ R) ∧
      ∃ F : Matrix ι ι ℂ,
        (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
        ∀ x y,
          ‖(if dst (point x) = src (point y) then 0 else e (M x y)) - F x y‖ ≤ Real.exp (-τ)

/-- Allowable localization parameters. -/
structure LocParams (u : Param) (d j k : ℕ) (ε τ R : ℝ) : Prop where
  eps_pos : 0 < ε
  eps_lt : ε < 1
  tau_pos : 0 < τ
  radius_pos : 0 < R
  mesh : u.L * (τ + (j + (k : ℝ)) * u.L) ≤ ε^3 * R^2 * j * (d : ℝ)^2

/-- Properties of a torsion test. -/
structure TorGood (B : Arena E u K) (d j : ℕ) [NeZero d]
    (t : u.Γ) (M : Matrix (Coord d j) (Coord d j) K) : Prop where
  rank : M.rank = Fintype.card (Coord d j)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (j * u.L^2)
  loc : ∀ ε τ R, LocParams u d j 1 ε τ R →
    Localizes E u Prod.fst (B.iso t) ε τ R M

/-- Properties of a formal test. -/
structure FormalGood (_B : Arena E u K) (d j k : ℕ) [NeZero d]
    (M : Matrix (Coord d j × Fin k) (Coord d j × Fin k) K) : Prop where
  rank : M.rank = Fintype.card (Coord d j × Fin k)
  integral : ∀ x y, IsIntegral ℤ (M x y)
  bound : ∀ x y (v : Arch K), ‖v (M x y)‖ ≤ Real.exp (((j : ℝ) + y.2.val - x.2.val) * u.L^2)
  tri : ∀ x y : Coord d j × Fin k, y.2 < x.2 → M x y = 0
  loc : ∀ ε τ R, LocParams u d j k ε τ R →
    Localizes E u (fun x ↦ x.1.1) 0 ε τ R M

/-- A matrix family supporting the archimedean tests.
`tor` is for translations by torsion, `formal` is for a translation in a
formal disk. In each the input and output are indexed by the pair grid
point / jet order. In `formal` we additionally use the probe, in order
of **decreasing** series degree (`0` corresponds to the top degree). -/
structure ArchKit (B : Arena E u K) where
  tor (d j : ℕ) (t : u.Γ) : Matrix (Coord d j) (Coord d j) K
  formal (d j k : ℕ) : Matrix (Coord d j × Fin k) (Coord d j × Fin k) K
  tor_good : ∀ d j [NeZero d], d ∣ u.D → (∃ n : ℕ, j = 2^n) →
    ∀ t, TorGood B d j t (tor d j t)
  formal_good : ∀ d j [NeZero d], d ∣ u.D → (∃ n : ℕ, j = 2^n) →
    ∀ k, FormalGood B d j k (formal d j k)

end OAI.NumberTheory.ShaFiniteness.Jets
