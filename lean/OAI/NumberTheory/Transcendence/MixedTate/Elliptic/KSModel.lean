module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LambertData
public import OAI.NumberTheory.Transcendence.Geo.Point.Ev
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model

/-!
# Modular curve models for Kuga–Sato forms: cubic coordinates

We need a choice of modular curve model over ℚ (see `Model`) with
additional data. In particular affine cubic coordinates for the family
and existence of regular functions corresponding to arbitrary rational
cusp forms. We include their expansions and certain valuative inequalities,
for studying the limits without needing a particular compactification
of the total space.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Filter Topology UpperHalfPlane ModularForm CongruenceSubgroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "ω" => tatePeriod
local notation "q₁" => Function.Periodic.qParam 1

/-- Valuation alternatives for the cubic `y² = 4x³−p x−q` and a cusp form
of weight `k` expressed as a scalar `h`. In case of potentially good reduction
we have good reduction in the given coordinates. Otherwise the cusp form
is strictly small compared with the scale. -/
def CuspBound {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (p q h : K) (k : ℕ) : Prop :=
  (v p ≤ 1 ∧ v q ≤ 1 ∧ v h ≤ 1 ∧ v (p^3 - 27*q^2) = 1) ∨
  (v p ^ 3 = v q ^ 2 ∧ v (p^3 - 27*q^2) < v p ^ 3 ∧ v h ^ 4 < v p ^ k)

/-- Holomorphic at 0, with Taylor coefficients in some ℤ[1/D]. -/
def GoodTaylor (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, iteratedDeriv n f 0 / n.factorial ∈
    Algebra.adjoin ℤ {(D : ℂ)⁻¹}

/-- Extra data on the base. -/
structure KSBase (M : ℕ) extends CurveModel M where
  p : Y.X.Raw
  q : Y.X.Raw
  reg_p : Y.X.RegOn Set.univ p
  reg_q : Y.X.RegOn Set.univ q
  disc (w : Y.X) : IsUnit (p w ^ 3 - 27 * q w ^ 2)
  /-- Scale (weight 1). -/
  s : ℍ → ℂ
  ne_s (z) : s z ≠ 0
  analytic_s (z : ℍ) : AnalyticAt ℂ (s ∘ ofComplex) (z : ℂ)
  cusp (k : ℕ) (f : CuspForm (Gamma1 M) k)
      (hf : ∀ n, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n) :
    ∃ h : Y.X.Raw, Y.X.RegOn Set.univ h ∧
      (∀ z, (u z).val.eval h = f z / s z ^ k) ∧
      ∀ {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
        (v : Valuation K Γ) (_hv : v.IsTrivialOn ℚ) (w : Y.X.pt K),
        CuspBound v (w.eval p) (w.eval q) (w.eval h) k
  qexp (r : Y.X.Raw) (hr : Y.X.RegOn Set.univ r) :
    ∃ (d : ℕ) (f : ℂ → ℂ), GoodTaylor f ∧ ∀ᶠ z : ℍ in atImInfty,
      (u z).val.eval r * q₁ z ^ d = f (q₁ z)
  qexp_s : ∃ f : ℂ → ℂ, GoodTaylor f ∧ f 0 = 1 ∧
    ∀ᶠ z : ℍ in atImInfty, s z = f (q₁ z)

/-- Extra data including coordinates on E. -/
structure KSModel (M : ℕ) extends Model M, KSBase M where
  /-- Base differential identity. -/
  beta (z : ℍ) :
    let a := (u z).val.eval p
    let b := (u z).val.eval q
    let d := fun r : Y.X.Raw => deriv (fun w => (u (ofComplex w)).val.eval r) z
    (3 / (2 * M) : ℂ) * (2 * a * d q - 3 * b * d p) / (a ^ 3 - 27 * b ^ 2) = ω * s z ^ 2

  /-- Affine part. -/
  aff : E.alg.X.Opens
  aff_mem {z : ℍ} {t : ℂ} : (exp z t).val.support ∈ aff ↔ exp z t ≠ 0
  x : E.alg.X.Raw
  y : E.alg.X.Raw
  reg_x : E.alg.X.RegOn aff x
  reg_y : E.alg.X.RegOn aff y
  cubic {w} (h : w ∈ aff) :
    y w ^ 2 = 4 * x w ^ 3 - E.alg.π.rawMap p w * x w - E.alg.π.rawMap q w

  deriv_x (z : ℍ) (t : ℂ) (h : exp z t ≠ 0) :
    HasDerivAt (fun v => (exp z v).val.eval x) (ω * s z * (exp z t).val.eval y) t
  /-- Detecting y = 0. -/
  y_zero (z : ℍ) (t : ℂ) (h : exp z t ≠ 0) :
    (exp z t).val.eval y = 0 ↔ exp z (2*t) = 0

  /-- Point construction in the affine part. -/
  point {R : Type} [CommRing R] (w : Y.X.pt R) (a b : R)
      (h : b ^ 2 = 4 * a ^ 3 - w.ev p * a - w.ev q) :
    ∃! e : E.pt w, Set.range e.val.hom ⊆ aff ∧ e.val.ev x = a ∧ e.val.ev y = b


  /-- Short-annulus uniformization between the nearest poles.
  On this domain all three variables of `L.X`, `L.Y` are small
  in the limiting region of interest. -/
  lambert : ∃ L : LambertData,
    ∀ (z : ℍ) (t Q U V : ℂ), q₁ z ^ M = Q → Complex.exp (ω * t) = U → U * V = Q →
      ‖U‖ < 1 → ‖V‖ < 1 →
      (exp z t).val.support ∈ aff ∧
      (exp z t).val.eval x = L.X Q U V / s z ^ 2 ∧
      (exp z t).val.eval y = L.Y Q U V / s z ^ 3

/-- Existence. -/
class KSModels : Prop where
  exists_ks (M : ℕ) (hM : 5 ≤ M) : Nonempty (KSModel M)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
