module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyBoundary
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLineLift
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist

/-!
# Polarized period disks and their limits

A limit theorem records the nilpotent orbit, limiting mixed Hodge
structure, and uniform recovery threshold. The mixed boundary criterion
applies these data in two variables and tests growth along vertical rays.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix Filter Topology
open MumfordTate.Spec
open MumfordTate.H.VHS (Horizontal)

variable {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

/-- Disk data: a positive period mapping with orthogonal-conjugate
flags and integral monodromy. As in `Boundary`, `T` is the *inverse*
monodromy on an upper half-plane with lower cutoff `r`. -/
structure IsPolarizedPeriodDisk (B : Pairing n) (m : ℤ) (T : Mat n) (r : ℝ) (f : ℂ → Fil n) : Prop where
  integral : ∃ M : Matrix n n ℤ, M.map (Int.castRingHom ℂ) = T
  isom : B.Isom T
  pure (z : ℂ) : r < z.im → Antipodal B m (f z)
  step (z : ℂ) : r < z.im → f (z + 1) = push T (f z)
  horizontal (z : ℂ) : r < z.im → Horizontal f z

/-- Mixed datum reaching the limit by estimates on a vertical ray.
The estimate on `W` is logarithmic-power growth with the index; on
`F` it is approximation to all orders in reciprocal log. Both
measured using the *squared* Hodge length of the pure datum. -/
structure ApproachesByHodgeLength (B : Pairing n) (m : ℤ) (T : Mat n) (f : ℂ → Fil n)
    (W F : Fil k) (J : Matrix n k ℂ) : Prop where
  rat : Groups.IsRationalPoint ℚ J
  fixed : T * J = J
  growth (j : ℤ) (x) : x ∈ W j → ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
    B.lengthSq (f (y * Complex.I)) (J *ᵥ x) ≤ C * y ^ (j - m)
  approx (p : ℤ) (x) : x ∈ F p → ∀ a : ℤ, ∀ᶠ y : ℝ in atTop, ∃ v ∈ f (y * Complex.I) p,
    B.lengthSq (f (y * Complex.I)) (J *ᵥ x - v) ≤ y ^ a

/-- IsPolarizedPeriodDisk-limit package with uniformity at fixed monodromy,
weight, pairing and level bound. Assigns the limiting flag on every
vertical disk (no constraints on what happens off such disks).

* `extend` expresses actual extension in a holomorphic gauge after
  suitable power covering, using `logarithm` to untwist (here we put a
  dummy weight argument in `HasLimitHodgeFiltration`).
* `pure`: recovery of a positive flag via the nilpotent orbit after
  height increment `C`. `horizontal` for variations with parameters:
  Griffiths horizontality passes to the limiting flags.
* `contains_after`: the two bounds along a fixed translate of the
  test ray suffice to land in the limit filtrations. -/
structure PeriodDiskLimit (B : Pairing n) (m : ℤ) (T : Mat n) where
  quasi : IsQuasiUnipotent T
  skew : B.Skew (logarithm T)
  C : ℝ
  /-- Limiting MHS, assigned flag. -/
  F : (ℂ → Fil n) → Fil n
  extend {r : ℝ} {f : ℂ → Fil n} : IsPolarizedPeriodDisk B m T r f →
    ∃ d, IsUnipotentCover T d ∧ HasLimitHodgeFiltration (logarithm T) (fun _ => ⊤) f d (F f)
  mhs {r : ℝ} {f : ℂ → Fil n} : IsPolarizedPeriodDisk B m T r f →
    ∃ M : Groups.MHS n, M.F = F f ∧ M.W = fun j => mw (logarithm T) (j - m)
  lowers {r : ℝ} {f : ℂ → Fil n} : IsPolarizedPeriodDisk B m T r f → Lowers (logarithm T) (F f)
  pure {r : ℝ} {f : ℂ → Fil n} : IsPolarizedPeriodDisk B m T r f →
    ∀ z : ℂ, r + C < z.im →
      Antipodal B m (push (NormedSpace.exp (z • logarithm T)) (F f))
  natural {r r' : ℝ} {f f' : ℂ → Fil n} : IsPolarizedPeriodDisk B m T r f → IsPolarizedPeriodDisk B m T r' f' →
    ∀ A : Mat n, IsUnit A → Commute A (logarithm T) →
    (∀ᶠ z in comap Complex.im atTop, f' z = push A (f z)) → F f' = push A (F f)
  bot {r : ℝ} {f : ℂ → Fil n} : IsPolarizedPeriodDisk B m T r f →
    ∀ p, (∀ z : ℂ, r < z.im → f z p = ⊥) → F f p = ⊥
  contains_after {r : ℝ} {f : ℂ → Fil n} : IsPolarizedPeriodDisk B m T r f →
    ∀ {k : Type} [Fintype k] {W G : Fil k} {J : Matrix n k ℂ},
      (∃ a : ℂ, ApproachesByHodgeLength B m T (fun w => f (w + a)) W G J) →
      (∀ p, (G p).map J.mulVecLin ≤ F f p) ∧
      ∀ j, (W j).map J.mulVecLin ≤ mw (logarithm T) (j - m)
  horizontal {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {r : ℝ} {f : X → ℂ → Fil n} {x : X} :
    (∀ᶠ y in 𝓝 x, IsPolarizedPeriodDisk B m T r (f y) ∧ ∀ z : ℂ, r < z.im → Horizontal (f · z) y) →
      Horizontal (fun y => F (f y)) x

/-- Nilpotent orbit and limiting MHS theorem with uniformity. -/
def PeriodDiskLimitTheory : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {m T r f},
    IsPolarizedPeriodDisk B m T r f → Nonempty (PeriodDiskLimit B m T)

/-- Criterion for admissibility of a mixed degeneration, via embedding
into limits of a polarized variation. -/
def MixedBoundaryCriterion : Prop :=
  ∀ {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]
    (B : Pairing n) (m : ℤ) (Tw Tz : Mat n) (r s : ℝ) (f : ℂ → ℂ → Fil n)
    (T : Mat k) (W : Fil k) (F : ℂ → Fil k) (J : Matrix n k ℂ),
    (∀ z : ℂ, s < z.im → IsPolarizedPeriodDisk B m Tw r (f · z)) →
    (∀ w : ℂ, r < w.im → IsPolarizedPeriodDisk B m Tz s (f w)) →
    Commute Tw Tz →
    Function.Injective J.mulVec →
    Tz * J = J * T →
    (∀ j, (W j).map T.mulVecLin ≤ W j) →
    (∀ z : ℂ, s < z.im → F (z + 1) = push T (F z)) →
    (∀ z : ℂ, s < z.im → ∃ M : Groups.MHS k, M.W = W ∧ M.F = F z) →
    (∀ z : ℂ, s < z.im → ∃ a : ℂ, ApproachesByHodgeLength B m Tw (fun w => f (w + a) z) W (F z) J) →
      AdmissibleBoundary T W F

variable {B : Pairing n} {m : ℤ} {T : Mat n} {r r' : ℝ} {f : ℂ → Fil n}

lemma IsPolarizedPeriodDisk.mono (h : IsPolarizedPeriodDisk B m T r f) (le : r ≤ r') : IsPolarizedPeriodDisk B m T r' f where
  integral := h.integral
  isom := h.isom
  pure z hz := h.pure z (le.trans_lt hz)
  step z hz := h.step z (le.trans_lt hz)
  horizontal z hz := h.horizontal z (le.trans_lt hz)

omit [DecidableEq k] in
lemma PeriodDiskLimit.contains (l : PeriodDiskLimit B m T) (h : IsPolarizedPeriodDisk B m T r f)
    {W G : Fil k} {J : Matrix n k ℂ} (rj : ApproachesByHodgeLength B m T f W G J) :
    (∀ p, (G p).map J.mulVecLin ≤ l.F f p) ∧
    ∀ j, (W j).map J.mulVecLin ≤ mw (logarithm T) (j - m) :=
  l.contains_after h ⟨0, by simpa⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MumfordTate.Spec

variable {n : Type} [DecidableEq n] [Fintype n]

theorem Antipodal.twist {B : Pairing n} {w : ℤ} {F : Filtration n} (h : Antipodal B w F) (k : ℤ) :
    Antipodal (B.twist k) (w - 2 * k) (fun p => F (p + k)) := by
  refine ⟨Pairing.Positive.twist h.1 k, fun p v => ?_⟩
  dsimp only
  rw [show w - 2 * k - p + 1 + k = w - (p + k) + 1 by omega, h.2]
  simp only [Pairing.twist_h_zero]

end OAI.NumberTheory.Transcendence.IteratedPeriods
