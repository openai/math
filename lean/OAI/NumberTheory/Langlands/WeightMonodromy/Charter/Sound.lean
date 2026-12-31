module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Scene
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Charter: local prescriptions

`Sound b u` for period rings `b`, local theory `u`.
With basic laws (e.g., pair has nilpotent N and open kernel),
this identifies:
* local goodness with continuity, plus de Rham if v|p;
* ht with jumps by embedding;
* wd and fmap with the full WD construction and its maps.

Ordinary tensors; directly on QpBar coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false

open scoped TensorProduct
open Function

namespace Sound

variable {p : ℕ} [Fact p.Prime]

section

variable {G : Type} [Group G] (X : FRep (QpBar p) G)

abbrev scalars : Module ℚ_[p] X := Module.compHom X (algebraMap ℚ_[p] (QpBar p))

attribute [local instance] scalars

theorem tower : IsScalarTower ℚ_[p] (QpBar p) X :=
  ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

attribute [local instance] tower

variable {A B : Type} [AddCommGroup A] [Module ℚ_[p] A] [AddCommGroup B] [Module ℚ_[p] B]

variable (A) in
abbrev T := X ⊗[ℚ_[p]] A

abbrev tensor (Y : FRep (QpBar p) G) (f : X →ₗ[QpBar p] Y) (g : A →ₗ[ℚ_[p]] B) :
    T X A →ₗ[QpBar p] T Y B :=
  TensorProduct.AlgebraTensorModule.map f g

abbrev times {R : Type} [CommRing R] [Algebra ℚ_[p] R] (a : R) :=
  tensor X X LinearMap.id (LinearMap.mul ℚ_[p] R a)

end

attribute [local instance] scalars tower

variable {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v}
variable (b : Beaker p) (u : Vista p s)

variable (p s) in
/-- Identify algebraic closures at p. -/
structure Lift where
  bar : AlgClosure s.K ≃+* QpBar p
  isometry : Isometry (fun x => bar (algebraMap s.K _ x))
  gal : AbsGal s.K →* Gp p
  conjugate (g x) : bar (g x) = gal g (bar x)
  f : ℕ
  size : v.q = p ^ f

section
variable (c : Lift p s)

section

variable (X : GaloisRep p s.K)

/-- De Rham periods. -/
def DdR : Submodule (QpBar p) (T X b.B) :=
  ⨅ g, LinearMap.ker (tensor X X (X.ρ g) (b.gal (c.gal g)).toLinearMap - LinearMap.id)

/-- Invariants span over B (already stable under coefficient scalar action). -/
def DeRham : Prop :=
  Submodule.span (QpBar p) { y | ∃ a : b.B, ∃ x ∈ DdR b c X, times X a x = y } = ⊤

def lattice (j : ℤ) :=
  LinearMap.range (LinearMap.mul ℚ_[p] b.B (b.t ^ j) ∘ₗ b.plus.val.toLinearMap)

/-- Filtered piece on the τ-component. -/
def step (τ : Socket s.K p) (j : ℤ) : Submodule (QpBar p) (T X b.B) :=
  DdR b c X ⊓ LinearMap.range (tensor X X LinearMap.id (lattice b j).subtype) ⊓
  ⨅ a : s.K, LinearMap.ker (times X (b.const (c.bar (algebraMap s.K _ a))) -
    τ.val a • LinearMap.id)

variable (H : OpenSubgroup (AbsGal s.K))

/-- Unramified part of fixed field. -/
def L₀ : IntermediateField ℚ_[p] (QpBar p) :=
  IntermediateField.fixedField (c.gal.comp H.toSubgroup.subtype).range ⊓
    IntermediateField.adjoin ℚ_[p] { z | ∃ n : ℕ, p.Coprime n ∧ z ^ n = 1 }

def descent (g : AbsGal s.K) :=
  tensor X X (X.ρ g) (b.act (c.gal g)).toLinearMap

/-- Semistable periods at H. -/
def D : Submodule (QpBar p) (T X b.S) :=
  ⨅ g : H, LinearMap.ker (descent b c X g - LinearMap.id)

def Semistable : Prop :=
  Module.finrank (QpBar p) (D b c X H) = Module.finrank ℚ_[p] (L₀ c H) * FRep.dim X

end

section

variable (H : OpenSubgroup (AbsGal s.K))
variable (τ : L₀ c H →ₐ[ℚ_[p]] QpBar p)

/-- Identification with the pair on any chosen component; we use H normal.
Statements on pairs only concern good objects semistable at H. -/
structure Fontaine where
  base : L₀ c H →ₐ[ℚ_[p]] b.S
  via (a) : b.inc (base a) = b.const a
  φ (X) : D b c X H ≃ₗ[QpBar p] D b c X H
  frobenius (X x) : (φ X x).val = tensor X X LinearMap.id b.φ.toLinearMap x
  t (X) : (u.wd X).r →ₗ[QpBar p] D b c X H
  identifies (X) : u.good X → Semistable b c X H →
    Injective (t X) ∧
    (∀ x : D b c X H, x ∈ Set.range (t X) ↔
      ∀ a, times X (base a) x = τ a • x.val) ∧
    (∀ x, (t X ((u.wd X).N x)).val = tensor X X LinearMap.id b.N (t X x)) ∧
    (∀ w x, (t X ((u.wd X).r.ρ w x)).val =
      descent b c X (s.send w) ((φ X ^ (-(s.deg w * c.f))) (t X x)))
  natural (X Y) (f : FRep.Hom X Y) : u.good X → u.good Y →
    Semistable b c X H → Semistable b c Y H →
    ∀ x, (t Y (u.fmap f x)).val = tensor X Y f.toLinearMap LinearMap.id (t X x)

end

structure AtP : Prop where
  good (X) : u.good X ↔ FRep.IsContinuous X ∧ DeRham b c X
  dde (X) : FiniteDimensional (QpBar p) (DdR b c X)
  labels (X) : u.good X → ∀ τ j,
    Module.finrank (QpBar p) (step b c X τ j) =
      ((u.ht X τ).filter (· ≤ -j)).card
  base (H) : FiniteDimensional ℚ_[p] (L₀ c H)
  dst (X H) : FiniteDimensional (QpBar p) (D b c X H)
  enough (X) : u.good X → ∀ H, ∃ J : OpenSubgroup (AbsGal s.K), J ≤ H ∧
    J.toSubgroup.Normal ∧ ∀ H' ≤ J, Semistable b c X H'
  wd (H : OpenSubgroup (AbsGal s.K)) : H.toSubgroup.Normal →
    ∀ τ, Nonempty (Fontaine b u c H τ)

end

def exponential {V : Type} [AddCommGroup V] [Module (QpBar p) V]
    (A : Module.End (QpBar p) V) : Module.End (QpBar p) V :=
  letI := Module.compHom V (algebraMap ℚ (QpBar p))
  IsNilpotent.exp A

/-- Identification via Deligne's formula at a specified tame cocycle. -/
structure Deligne (c : s.W → QpBar p) where
  t (X) (h : u.good X) : (u.wd X).r ≃ₗ[QpBar p] X
  formula (X h w x) : X.ρ (s.send w) (t X h x) =
    t X h (exponential (c w • (u.wd X).N) ((u.wd X).r.ρ w x))
  natural (X Y h k) (f : FRep.Hom X Y) (x) :
    t Y k (u.fmap f x) = f (t X h x)

variable (p s) in
/-- Tame parameter via roots of uniformizer. -/
structure Tame where
  π : s.K
  uniformizer : π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ x : s.K, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖
  root : ℕ → AlgClosure s.K
  z : ℕ → AlgClosure s.K
  val : root 0 = algebraMap _ _ π
  compat (n) : root (n+1) ^ p = root n ∧ z (n+1) ^ p = z n
  primitive (n) : IsPrimitiveRoot (z n) (p ^ n)
  exponent : s.W → ℤ_[p]
  kummer (w n) : s.send w (root n) =
    z n ^ (PadicInt.toZModPow n (exponent w)).val * root n
  c : s.W → QpBar p
  value (w) : c w = algebraMap ℚ_[p] (QpBar p) (exponent w)
  cocycle (w w') : c (w * w') = c w + (v.q : QpBar p) ^ (s.deg w) * c w'
  nonzero (U : Set (AbsGal s.K)) : IsOpen U → 1 ∈ U →
    ∃ w, s.send w ∈ U ∧ s.deg w = 0 ∧ c w ≠ 0

structure Away : Prop where
  good (X) : u.good X ↔ FRep.IsContinuous X
  -- All shifts (in particular can set to zero at a Frobenius), and basis scalings
  wd : ∃ t : Tame p s, ∀ d a : QpBar p, d ≠ 0 →
    Nonempty (Deligne u (fun w => d * (t.c w + a * ((v.q : QpBar p) ^ s.deg w - 1))))

end Sound

/-- Local prescriptions. -/
structure Sound {p : ℕ} [Fact p.Prime] (b : Beaker p)
    {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v} (u : Vista p s) : Prop where
  models (X : GaloisRep p s.K) : FRep.IsContinuous X →
    ∃ E : IntermediateField ℚ_[p] (QpBar p), FiniteDimensional ℚ_[p] E ∧
    ∃ Y : FRep E (AbsGal s.K), Y.IsContinuous ∧ (Y.baseChange (QpBar p)).Iso X
  here : v.p.val = p → ∃ c, Sound.AtP b u c
  away : v.p.val ≠ p → Sound.Away u

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
