module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSFlag
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open H VHS Matrix Filter Topology

abbrev Mat (n : Type) := Matrix n n ℂ
abbrev Filtration (n : Type) := Fil (n → ℂ)

/-- Reference Hermitian pairing for complex Hodge structures of bounded level. -/
structure Pairing (n : Type) [DecidableEq n] [Fintype n] where
  Q : Mat n
  herm : Q.IsHermitian
  isUnit : IsUnit Q
  L : ℕ

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Act on all steps of a flag. -/
def push (g : Mat n) (F : Filtration n) : Filtration n :=
  fun p => (F p).map g.mulVecLin

namespace Pairing

variable (B : Pairing n)

/-- Convert to SESQ. -/
def h : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun := fun w => star v ⬝ᵥ B.Q *ᵥ w
      map_add' := by simp [mulVec_add]
      map_smul' := by simp [mulVec_smul] }
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

/-- Model with dummy marking. -/
def model : Model (n → ℂ) where
  h := B.h
  symm := ⟨fun x y => by
    change star (star x ⬝ᵥ B.Q *ᵥ y) = star y ⬝ᵥ B.Q *ᵥ x
    rw [Matrix.star_dotProduct, star_star, star_mulVec, B.herm.eq, dotProduct_mulVec]⟩
  nondeg y hy := by
    let := B.isUnit.invertible
    apply Matrix.mulVec_injective_of_invertible B.Q
    rw [mulVec_zero]
    ext i
    specialize hy (star (Pi.single i 1))
    change star _ ⬝ᵥ B.Q *ᵥ y = 0 at hy
    simpa using hy
  Λ := Set.range (Pi.basisFun ℂ n)
  spans := Module.Basis.span_eq _
  closed := (Set.finite_range _).isClosed
  discrete := (Set.finite_range _).isDiscrete
  lo := -B.L
  hi := B.L
  le := by omega

lemma model_h (x y : n → ℂ) : B.model.h x y = star x ⬝ᵥ B.Q *ᵥ y := rfl

abbrev steps := B.model.steps

/-- Complex Hodge flag: complementary orthogonal projections, positivity. -/
abbrev Positive (F : Filtration n) : Prop := B.model.Positive F

/-- Real polarized Hodge flag (weight zero). -/
structure Pure (F : Filtration n) : Prop where
  symm : B.Q.IsSymm
  anti : Antitone F
  top : F (-B.L) = ⊤
  bot : F (B.L + 1) = ⊥
  compl (p : ℤ) : IsCompl (F p) ((F (1 - p)).comap (starLinearEquiv ℂ).toLinearMap)
  iso (p : ℤ) (x y : n → ℂ) : x ∈ F p → y ∈ F (1 - p) → x ⬝ᵥ B.Q *ᵥ y = 0
  pos (p : ℤ) (x : n → ℂ) : x ≠ 0 → x ∈ F p → star x ∈ F (-p) →
    0 < (-1 : ℝ)^p * (star x ⬝ᵥ B.Q *ᵥ x).re

abbrev IsRat := Groups.IsRationalPoint ℚ B.Q

/-- Complex isometry (need not be real). -/
def Isom (g : Mat n) : Prop := gᴴ * B.Q * g = B.Q

def Skew (X : Mat n) : Prop := Xᴴ * B.Q + B.Q * X = 0

variable (F : Filtration n)

open Classical in
/-- Projector onto `F p`, defined when `Positive`. -/
def P (p : ℤ) : Mat n :=
  if hf : B.Positive F then LinearMap.toMatrix' (Flag.P ⟨F, hf⟩ p).toLinearMap else 0

def gr (p : ℤ) := B.P F p - B.P F (p + 1)

/-- Infinitesimal Hodge circle action. -/
def A := ∑ p ∈ B.steps, ((-2 * Complex.I * p : ℂ)) • B.gr F p

/-- Weil operator. -/
def C := ∑ p ∈ B.steps, ((-1 : ℂ) ^ p) • B.gr F p

/-- Hodge metric. -/
def H := B.Q * B.C F

end Pairing

/-- Matrix of a projection with given image. -/
structure Projects (R : Mat n) (S : Submodule ℂ (n → ℂ)) : Prop where
  mem (x : n → ℂ) : R *ᵥ x ∈ S
  fix (x : n → ℂ) : x ∈ S → R *ᵥ x = x

/-- A filtration framed by projections. -/
def ProjectsFil (R : ℤ → Mat n) (F : Filtration n) : Prop :=
  ∀ p, Projects (R p) (F p)

variable {r : Type} [DecidableEq r] [Fintype r]

def pencil (N : r → Mat n) (z : r → ℂ) := ∑ i, z i • N i

def shift (N : r → Mat n) (z : r → ℂ) := NormedSpace.exp (pencil N z)

namespace Pairing

structure Logs (B : Pairing n) (N : r → Mat n) : Prop where
  nil (i : r) : IsNilpotent (N i)
  comm (i j : r) : Commute (N i) (N j)
  skew (i : r) : B.Skew (N i)

end Pairing

/-- High in the tube. -/
def High (c : ℝ) (z : r → ℂ) : Prop := ∀ i, c < (z i).im

def qexp (z : r → ℂ) : r → ℂ :=
  fun i => Complex.exp (2 * Real.pi * Complex.I * z i)

omit [DecidableEq r] [Fintype r] in
lemma qexp_apply (z : r → ℂ) (i : r) :
    qexp z i = Complex.exp (2 * Real.pi * Complex.I * z i) := rfl

def deep (r : Type) [Fintype r] : Filter (r → ℂ) := comap qexp (𝓝 0)

/-- Lowers filtration by one. -/
def Lowers (X : Mat n) (F : Filtration n) : Prop :=
  ∀ p v, v ∈ F p → X *ᵥ v ∈ F (p - 1)

open scoped Matrix.Norms.Operator

namespace Pairing

/-- Untwisted extension at a corner with positivity in a filled-in polydisc. -/
structure Corner (B : Pairing n) (N : r → Mat n) (G : (r → ℂ) → Filtration n) : Prop
    extends Logs B N where
  framed : ∃ R : (r → ℂ) → ℤ → Mat n, (∀ p, AnalyticAt ℂ (R · p) 0) ∧
    ∀ᶠ q in 𝓝 (0 : r → ℂ), ProjectsFil (R q) (G q)
  pos : ∃ c : ℝ, ∀ z, High c z → ∀ q,
    (∀ i, ‖q i‖ ≤ Real.exp (-(2 * Real.pi * (z i).im))) →
    B.Positive (push (shift N z) (G q))
  lowers : ∀ᶠ q in 𝓝 (0 : r → ℂ), ∀ i, q i = 0 → Lowers (N i) (G q)


/-- Variation with given commuting monodromies on a product of punctured discs. -/
structure Tube (B : Pairing n) (T : r → Mat n) (F : (r → ℂ) → Filtration n) : Prop where
  isom (i : r) : B.Isom (T i)
  comm (i j : r) : Commute (T i) (T j)
  pos (z) : High 0 z → B.Positive (F z)
  horiz (z) : High 0 z → Horizontal F z
  step (z) : High 0 z → ∀ i, F (z + Pi.single i 1) = push (T i) (F z)

/-- Sector bound on classes (and the monodromy pencil applied to them). -/
def ClassBound (B : Pairing n) (N : r → Mat n) (F : (r → ℂ) → Filtration n) : Prop :=
  ∀ m : ℝ, ∃ c : ℝ, ∀ᶠ z in deep r, (∀ i, |(z i).re| ≤ 1) →
    ∀ v ∈ F z 0, (∀ j, ∃ a : ℤ, ↑a = v j) → (star v ⬝ᵥ B.Q *ᵥ v).re ≤ m →
      ‖v‖ ≤ c ∧ ‖pencil N z *ᵥ v‖ ≤ c

end Pairing

/-- Logarithmic extension of the untwisted filtration, with positivity. -/
def CornerExtension : Prop :=
  ∀ {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
    (B : Pairing n) (N : r → Mat n) F,
    B.Logs N → B.Tube (fun i => NormedSpace.exp (N i)) F →
      ∃ G, B.Corner N G ∧ ∀ᶠ z in deep r, F z = push (shift N z) (G (qexp z))


/-- Asymptotics for corners, applied to a period. -/
def CornerBound : Prop :=
  ∀ {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
    (B : Pairing n) (N : r → Mat n) G (F : (r → ℂ) → Filtration n),
    B.Corner N G → B.IsRat → (∀ i, Groups.IsRationalPoint ℚ (N i)) →
    (∀ᶠ z in deep r, B.Pure (F z) ∧ F z = push (shift N z) (G (qexp z))) →
      B.ClassBound N F

/-- Local Hodge-locus finiteness input. -/
def LocalCDK : Prop :=
  ∀ {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
    (B : Pairing n) (T : r → Mat n) F,
    B.Tube T F → B.IsRat → (∀ i j l, ∃ a : ℤ, ↑a = T i j l) →
    (∀ z, High 0 z → B.Pure (F z)) →
      ∃ (k : ℕ) (N : r → Mat n), ∃ G, 0 < k ∧
        (∀ i, Groups.IsRationalPoint ℚ (N i)) ∧
        (∀ i, T i = 1 → N i = 0) ∧
        (∀ i, NormedSpace.exp (N i) = T i ^ k) ∧
        B.Corner N G ∧
        (∀ᶠ z in deep r, F ((k : ℂ) • z) = push (shift N z) (G (qexp z))) ∧
        B.ClassBound N (fun z => F ((k : ℂ) • z))

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
