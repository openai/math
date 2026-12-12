module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NProd
public import OAI.NumberTheory.Transcendence.Geo.Kahler.BettiLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti

/-!
# Motivated cycles

André's motivated classes on connected smooth projective varieties,
over the algebraic numbers. We use rational spans, so trace and
hyperplane normalizations don't matter.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

namespace SP

variable (X : SP)

def cycleClass {a : ℕ} (c : X.alg.Cycles a) : X.H ℚ (2 * a) :=
  extendH ℤ ℚ X.pt _ <| πH ℤ _ _ <|
    c.bettiClass (algebraMap qbar ℂ) c.support

inductive IsCycleClass : (i : ℤ) → X.H ℚ i → Prop where
  | mk {a : ℕ} (c : X.alg.Cycles a) : IsCycleClass _ (X.cycleClass c)

/-- Rational subspace of algebraic cycle classes. -/
def algebraic (i : ℤ) : Submodule ℚ (X.H ℚ i) :=
  Submodule.span ℚ {x | X.IsCycleClass i x}

/-- Projective embedding. -/
structure Emb where
  ι : Type
  [finite : Finite ι]
  [nonempty : Nonempty ι]
  map : X.alg ⟶ (projectiveSpace ι).alg
  closed : IsClosedImmersion map.hom

attribute [instance] Emb.finite Emb.nonempty

variable {X} {i : ℤ}

/-- Hyperplane class up to normalization: pull back an ambient generator. -/
def Emb.Polarity (e : X.Emb) (L : X.H ℚ 2) : Prop :=
  ∃ h, (∀ y, ∃ a : ℚ, a • h = y) ∧ L = pullH ℚ (e.map.an qc) 2 h

/-- Reversal of primitive strings with specified scaling. If `u` is
primitive of degree dim−n, send Lʳu to c(n,r) times Lⁿ⁻ʳu. -/
def Reversal (c : ℕ → ℕ → ℚ) (L : X.H ℚ 2)
    (s : X.H ℚ i →ₗ[ℚ] X.H ℚ (2 * X.dim - i)) : Prop :=
  ∀ n r : ℕ, (hr : r ≤ n) → ∀ (h : r * 2 + ((X.dim : ℤ) - n) = i) u,
    (cupOp ℚ X.pt).Primitive X.dim L n u →
      s ((cupOp ℚ X.pt).powMul L r h u) =
        c n r • (cupOp ℚ X.pt).powMul L (n-r) (by omega) u

variable (X)

abbrev Trace : Type := X.H ℚ (2 * X.dim) ≃ₗ[ℚ] ℚ

variable {X}

/-- PD pushforward, up to trace normalizations. -/
def IsPush {Y : SP} (f : X.alg ⟶ Y.alg) {j : ℤ}
    (x : X.H ℚ i) (y : Y.H ℚ j) : Prop :=
  ∃ (_ : i - 2 * X.dim = j - 2 * Y.dim) (tX : X.Trace) (tY : Y.Trace),
    ∀ z : Y.H ℚ (2 * Y.dim - j),
      tY (cupH (by omega) y z) =
        tX (cupH (by omega) x (pullH ℚ (f.an qc) _ z))

variable (X)

/-- Span of pushforwards of α ∪ *β on X×Y for algebraic cycle classes
α, β. Here `allowed` records which polarizations are considered;
`c` records the star convention, see `Reversal`. -/
def motivatedSpan (c : ℕ → ℕ → ℚ)
    (allowed : (Y : SP) → (X.prod Y).H ℚ 2 → Prop)
    (i : ℤ) : Submodule ℚ (X.H ℚ i) :=
  Submodule.span ℚ {x |
    ∃ (Y : SP) (a b : ℤ), ∃ α ∈ (X.prod Y).algebraic a, ∃ β ∈ (X.prod Y).algebraic b,
      ∃ L, allowed Y L ∧
      ∃ s, Reversal (i := b) c L s ∧
        IsPush (X.fst Y) (cupH rfl α (s β)) x}

/-- Motivated classes. See `motivatedSpan`.
We use arbitrary projective embeddings to polarize;
we use the Lefschetz involution (reverse the string). -/
def motivated (i : ℤ) : Submodule ℚ (X.H ℚ i) :=
  X.motivatedSpan (fun _ _ => 1) (fun _ L => ∃ e, Emb.Polarity e L) i

end SP

end OAI.NumberTheory.Transcendence.MixedTate.Andre
