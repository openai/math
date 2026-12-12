module

import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.LimitFiltration

/-!
# Some backing for the VHS contracts

Packages LatticeSplittings. Credits as there and cf. OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.PolarizedNilpotentOrbit.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Groups Matrix Function Module

/-- Standard basis adapted to W, with given weights.
Same as OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift.Flame's Aligned; and compares with AdaptW
in OAI.NumberTheory.Transcendence.IteratedPeriods.J. -/
def Adapted {n : Type} (W : ℤ → Submodule ℂ (n → ℂ)) (wt : n → ℤ) : Prop :=
  ∀ k v, v ∈ W k ↔ ∀ i, k < wt i → v i = 0

namespace LatticeSplittings

local notation "iq" => Int.castRingHom ℚ

/-- Standard lattice in these rational coordinates. -/
def Integral {n : Type} (v : n → ℚ) : Prop := ∃ u : n → ℤ, iq ∘ u = v

local notation "glZ" => GeneralLinearGroup.map (algebraMap ℤ ℂ)

structure IntegralSplittingLaws : Prop where
  split_mono {n m : Type} [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]
      (p : Matrix m n ℚ) (hp : Injective p.mulVec) :
      ∃ (g : GL n ℚ) (M : Matrix m n ℤ) (S : Matrix n m ℤ),
        S * M = 1 ∧ p * g.val = M.map iq
  split_epi {n m : Type} [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]
      (p : Matrix n m ℚ) (hp : Surjective p.mulVec) :
      ∃ (g : GL n ℚ) (M : Matrix n m ℤ) (S : Matrix m n ℤ),
        M * S = 1 ∧ g.val * p = M.map iq
  intersection {n m : Type} [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]
      {M : Matrix m n ℤ} {S : Matrix n m ℤ} (h : S * M = 1) (v : n → ℚ) :
      Integral (M.map iq *ᵥ v) ↔ Integral v
  image {n m : Type} [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]
      {M : Matrix n m ℤ} {S : Matrix m n ℤ} (h : M * S = 1) (v : n → ℚ) :
      Integral v ↔ ∃ u : m → ℚ, Integral u ∧ M.map iq *ᵥ u = v
  adapt {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) :
    ∃ (g : GL n ℤ) (w : n → ℤ),
      Adapted (fun k => (M.W k).map (glZ g).val.mulVecLin) w

end LatticeSplittings

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

def AntipodalCriterion : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {F w},
    IteratedPeriods.Antipodal B w F ↔ B.Positive F ∧ ∀ j, (B.P F j).map (starRingEnd ℂ) = 1 - B.P F (w-j+1)

namespace MonodromyWeights

/-! Here Centered and lower_pow from
`PeriodRelations/Joint/Support/Filtration`; port to limit imports. -/

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
  {N : Matrix n n K} {W W' : ℤ → Submodule K (n → K)}

/-- Characterizing properties of a monodromy filtration centered at zero.
The condition on opposite grading is given as injectivity and surjectivity modulo
the lower step. Well-definedness is automatic from lowering; see `lower_pow`. -/
structure Centered (N : Matrix n n K) (W : ℤ → Submodule K (n → K)) : Prop where
  mono : Monotone W
  lo : ∃ j, W j = ⊥
  hi : ∃ j, W j = ⊤
  lower {j v} : v ∈ W j → N *ᵥ v ∈ W (j - 2)
  inj (j : ℕ) {v} : v ∈ W j → N ^ j *ᵥ v ∈ W (- (j:ℤ) - 1) → v ∈ W (j - (1:ℤ))
  surj (j : ℕ) {v} : v ∈ W (-(j:ℤ)) → ∃ u ∈ W j, v - N ^ j *ᵥ u ∈ W (- (j:ℤ) - 1)

theorem Centered.lower_pow (h : Centered N W) (j : ℕ) {i v} (hv : v ∈ W i) :
    N ^ j *ᵥ v ∈ W (i - 2 * j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, show i - 2 * (j+1 : ℕ) = i - 2 * j - 2 by omega]
    exact h.lower ih

/-- `mw` is characterized by the centering property; and the
trivial case. -/
def ReadsCentered : Prop :=
  (∀ {n : Type} [DecidableEq n] [Fintype n] {N : Mat n},
    IsNilpotent N → ∀ W, Centered N W ↔ W = mw N) ∧
  ∀ {n : Type} [DecidableEq n] [Fintype n] (j : ℤ),
    mw (0 : Mat n) j = if 0 ≤ j then ⊤ else ⊥

end MonodromyWeights

open NormedSpace Filter Topology

open scoped Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Elementary untwist calculation for reading GeometricPeriods; cf. also e.g.
OAI.NumberTheory.Transcendence.MumfordTate.Spec.V.Monodromy, OAI.NumberTheory.Transcendence.IteratedPeriods.CanonicalAnalytic. -/
lemma untwist_read {A B : Filtration n} {E G : Mat n}
    (e : A = push (exp E * G) B) :
    push (exp (-E)) A = push G B := by
  rw [e, ← push_mul, ← mul_assoc]
  have he : exp (-E) * exp E = exp (-E + E) := (exp_add_of_commute (Commute.refl E).neg_left).symm
  rw [he,
      neg_add_cancel, exp_zero, one_mul]

lemma gauge_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → Mat n} {x}
    (h : AnalyticAt ℂ g x) (hx : g x = 1) :
    (∀ᶠ y in 𝓝 x, IsUnit (g y)) ∧ ∀ F, push (g x) F = F :=
  ⟨h.continuousAt (Units.isOpen.mem_nhds (by rw [hx]; exact isUnit_one)), fun _ => by rw [hx, push_one]⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
