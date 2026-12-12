module

public import OAI.NumberTheory.Transcendence.Drive.Operations
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.FiniteType

/-!
# Transport of independent columns: abstract pairing data

Carrier for a paired comparison; expressions (+, ⊗); transport conclusion.
For EP, thm:transport. Coordinates, matrices act on columns.

`Pair.Transportable` strengthens the conclusion by always taking the original complex
embedding on the right, and by removing the quantitative hypotheses. We need only a family
for the row (rather than for each slot of the expression). See the docstring there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Filter Matrix Groups Drive

variable {K : IntermediateField ℚ ℂ}
variable {p : ℕ} [Fact p.Prime]
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

namespace Drive.Vertex

variable (V : Vertex K ι) (W : Vertex K κ)

/-- Tensor product. -/
def tens : Vertex K (ι × κ) where
  P := glTens (V.P, W.P)
  gal := glTens.comp (V.gal.prod W.gal)

@[simp]
theorem tens_P :
    (V.tens W).P = glTens (V.P, W.P) := rfl

@[simp]
theorem tens_gal (σ : GK K) :
    (V.tens W).gal σ = glTens (V.gal σ, W.gal σ) := rfl

/-- ℓ-adic component. -/
def galProj (ℓ : Nat.Primes) : GK K →* GL ι ℤ_[ℓ.1] :=
  (GeneralLinearGroup.map (ZHat.proj ℓ)).comp V.gal

variable (ℓ : Nat.Primes)

@[simp]
theorem unit_galProj (σ : GK K) :
    (unit K ι).galProj ℓ σ = 1 :=
  map_one (GeneralLinearGroup.map (ZHat.proj ℓ))

@[simp]
theorem sum_galProj (σ : GK K) :
    (V.sum W).galProj ℓ σ = glSum (V.galProj ℓ σ, W.galProj ℓ σ) :=
  map_glSum _ _ _

@[simp]
theorem tens_galProj (σ : GK K) :
    (V.tens W).galProj ℓ σ = glTens (V.galProj ℓ σ, W.galProj ℓ σ) :=
  map_glTens _ _ _

@[simp]
theorem map_galProj (n : ℕ) (σ : GK K) :
    GeneralLinearGroup.map (PadicInt.toZModPow n) (V.galProj ℓ σ) =
      V.galMod (ℓ.1 ^ n) σ := by
  ext i j
  exact (ZHat.mod_prime_pow ℓ n _).symm

end Drive.Vertex

namespace Exponential.Transport

/-- Comparison data of a paired expression over `K`, at special embedding(s). -/
@[ext]
structure Pair (K : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    (ι : Type) [DecidableEq ι] [Fintype ι] where
  left : Vertex K ι
  right : Vertex K ι
  /-- de Rham transport left-to-right. -/
  tr : GL ι ℂ_[p]
  /-- Étale transport left-to-right at ℓ; unconstrained for small ℓ. -/
  tt : (ℓ : Nat.Primes) → GL ι ℤ_[ℓ.1]

namespace Pair

variable (X : Pair K p ι) (Y : Pair K p κ)

/-- Trivial pair. This includes the empty sum and empty tensor product. -/
def trivial (K : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    (ι : Type) [DecidableEq ι] [Fintype ι] :
    Pair K p ι where
  left := .unit K ι
  right := .unit K ι
  tr := 1
  tt _ := 1

/-- Direct sum. -/
def sum : Pair K p (ι ⊕ κ) where
  left := X.left.sum Y.left
  right := X.right.sum Y.right
  tr := glSum (X.tr, Y.tr)
  tt ℓ := glSum (X.tt ℓ, Y.tt ℓ)

/-- Tensor product. -/
def tens : Pair K p (ι × κ) where
  left := X.left.tens Y.left
  right := X.right.tens Y.right
  tr := glTens (X.tr, Y.tr)
  tt ℓ := glTens (X.tt ℓ, Y.tt ℓ)

@[simp] theorem trivial_left :
    (trivial K p ι).left = .unit K ι := rfl
@[simp] theorem trivial_right :
    (trivial K p ι).right = .unit K ι := rfl
@[simp] theorem trivial_tr : (trivial K p ι).tr = 1 := rfl
@[simp] theorem trivial_tt (ℓ) : (trivial K p ι).tt ℓ = 1 := rfl

@[simp] theorem sum_left :
    (X.sum Y).left = X.left.sum Y.left := rfl
@[simp] theorem sum_right :
    (X.sum Y).right = X.right.sum Y.right := rfl
@[simp] theorem sum_tr :
    (X.sum Y).tr = glSum (X.tr, Y.tr) := rfl
@[simp] theorem sum_tt (ℓ) :
    (X.sum Y).tt ℓ = glSum (X.tt ℓ, Y.tt ℓ) := rfl

@[simp] theorem tens_left :
    (X.tens Y).left = X.left.tens Y.left := rfl
@[simp] theorem tens_right :
    (X.tens Y).right = X.right.tens Y.right := rfl
@[simp] theorem tens_tr :
    (X.tens Y).tr = glTens (X.tr, Y.tr) := rfl
@[simp] theorem tens_tt (ℓ) :
    (X.tens Y).tt ℓ = glTens (X.tt ℓ, Y.tt ℓ) := rfl

/-- Full passage at ℓ; varies the left and right extension choices (`δ` and `σ`
respectively). -/
def pass (ℓ : Nat.Primes) (δ σ : GK K) : GL ι ℤ_[ℓ.1] :=
  X.right.galProj ℓ σ * X.tt ℓ * X.left.galProj ℓ δ

@[simp]
theorem trivial_pass (ℓ) (δ σ : GK K) :
    (trivial K p ι).pass ℓ δ σ = 1 := by simp [pass]

@[simp]
theorem sum_pass (ℓ) (δ σ : GK K) :
    (X.sum Y).pass ℓ δ σ =
    glSum (X.pass ℓ δ σ, Y.pass ℓ δ σ) := by
  simp only [pass, sum_right, sum_left, sum_tt, Vertex.sum_galProj, ← map_mul]
  rfl

@[simp]
theorem tens_pass (ℓ) (δ σ : GK K) :
    (X.tens Y).pass ℓ δ σ =
    glTens (X.pass ℓ δ σ, Y.pass ℓ δ σ) := by
  simp only [pass, tens_right, tens_left, tens_tt, Vertex.tens_galProj, ← map_mul]
  rfl

end Pair

/-- Span of the columns over ℚ_ℓ. -/
def ellSpan (ℓ : Nat.Primes) (C : Submodule ℚ (ι → ℚ)) :
    Submodule ℚ_[ℓ.1] (ι → ℚ_[ℓ.1]) :=
  Submodule.span _ ((fun (v : ι → ℚ) i => (v i : ℚ_[ℓ.1])) '' (C : Set (ι → ℚ)))

/-- Test a rational column against a de Rham row by the period matrix. -/
def row (V : Vertex K ι) (α : ι → ℂ) : (ι → ℚ) →ₗ[ℚ] ℂ where
  toFun v := α ⬝ᵥ (V.P.val *ᵥ fun i => (v i : ℂ))
  map_add' v w := by
    have : (fun i => ((v+w) i : ℂ)) =
        (fun i => (v i : ℂ)) + fun i => (w i : ℂ) := by ext; simp
    rw [this, mulVec_add, dotProduct_add]
  map_smul' q v := by
    have : (fun i => ((q • v) i : ℂ)) = q • fun i => (v i : ℂ) := by
      ext
      simp [Algebra.smul_def]
    rw [this, mulVec_smul, dotProduct_smul, RingHom.id_apply]

/-- The kernel of a family of right tests. `β` is a row of regular functions.
This is a rational subspace (the intersection of the kernels). -/
def familyKernel (V : Vertex K ι) {A : Type} [CommRing A] [Algebra qbar A]
    (β : ι → A) : Submodule ℚ (ι → ℚ) :=
  ⨅ z : A →ₐ[qbar] ℂ, LinearMap.ker (row V (z ∘ β))

theorem mem_familyKernel {V : Vertex K ι} {A : Type} [CommRing A] [Algebra qbar A]
    {β : ι → A} {v : ι → ℚ} :
    v ∈ familyKernel V β ↔ ∀ z : A →ₐ[qbar] ℂ, row V (z ∘ β) v = 0 := by
  simp [familyKernel]

/-- Transport conclusion at ℓ for passage matrix T. -/
def Transverse (ℓ : Nat.Primes) (C W : Submodule ℚ (ι → ℚ)) (T : GL ι ℤ_[ℓ.1]) : Prop :=
  let g := glLinear (GeneralLinearGroup.map (algebraMap ℤ_[ℓ.1] ℚ_[ℓ.1]) T)
  (ellSpan ℓ C).map g.toLinearMap ⊓ ellSpan ℓ W = ⊥

namespace Pair

variable (X : Pair K p ι) (ρ : qbar →+* ℂ_[p])

/-- Transported row, `α τ⁻¹`. -/
def rowP (α : ι → qbar) : ι → ℂ_[p] :=
  (ρ ∘ α) ᵥ* (X.tr⁻¹).val

/-- For large ℓ, get transversality between rational subspaces C and W by some
passage (using only Galois elements also fixing any prescribed number field `F`). -/
def CanMove (C W : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ F : IntermediateField ℚ ℂ, [NumberField F] →
    ∀ᶠ ℓ : Nat.Primes in cofinite,
      ∃ δ σ : GK K, (δ : GQ) ∈ GK F ∧ (σ : GQ) ∈ GK F ∧
        Transverse ℓ C W (X.pass ℓ δ σ)

/-- EP transport conclusion, strengthened. Choose:

* algebraic left row `α`;
* an affine family with coordinate ring `A`, p-adic point `z`, and regular-functions
  row `β` specializing to `α τ⁻¹` (in EP take the regular-functions inverse transport
  on Z composed with `α`; here no need for the family to encode anything else, basic
  specialization suffices, and the p-adic point needn't be generic);
* rational `C` testing injectively on the left;
* field `F` as in `CanMove` (can include all fields of definition needed).

Then for sufficiently large primes, there is a passage to the original right complex
embedding, giving transversality for `C` against the rational kernel on the right
(common kernel over all parameters).
-/
def Transportable : Prop :=
  ∀ (α : ι → qbar)
    (A : Type) [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A]
    (z : A →+* ℂ_[p]) (_ : z.comp (algebraMap qbar A) = ρ)
    (β : ι → A) (_ : z ∘ β = X.rowP ρ α)
    (C : Submodule ℚ (ι → ℚ)),
    Set.InjOn (row X.left (qbar.val ∘ α)) C →
      X.CanMove C (familyKernel X.right β)

end Pair
end Exponential.Transport
end OAI.NumberTheory.Transcendence
