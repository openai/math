module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Defs
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]

def cutBall (K : Span F) (v : AbsoluteValue F ℝ) : Set F :=
  {x | x ∈ K ∧ v x ≤ 1}

/-- Intersection-of-valuations presentation, finite pole sets. -/
structure Cuts (S : Set (AbsoluteValue F ℝ)) (K R : Span F) : Prop where
  safe : Safe K
  field : frac R = K
  mem {x : F} : x ∈ R ↔ x ∈ K ∧ ∀ v ∈ S, v x ≤ 1
  ultra : ∀ v ∈ S, IsNonarchimedean v
  finite : ∀ x ∈ K, (cutBall K '' {v | v ∈ S ∧ 1 < v x}).Finite

/-- Local surface. Every listed valuation has strictly submaximal center. -/
structure Sheet (S : Set (AbsoluteValue F ℝ)) (K R m : Span F) : Prop where
  cuts : Cuts S K R
  noeth : Noeth R R
  point : Local R m
  below : ∀ v ∈ S, ∃ x ∈ m, v x = 1

/-- Kummer class with prescribed local roots of values. -/
structure CutRoot (S : Set (AbsoluteValue F ℝ)) (K : Span F) (n : ℕ) (f : F) : Prop where
  ne : f ≠ 0
  mem : f ∈ K
  root : ∀ v ∈ S, ∃ x ∈ K, v (f * x ^ n) = 1

def Cartier (K R : Span F) (n : ℕ) (f : F) : Prop :=
  ∃ x ∈ K, UnitAt R (f * x ^ n)

/-- A primitive r-th root in the residue field. -/
structure Spoke (R m : Span F) (r : ℕ) (η : F) : Prop where
  unit : UnitAt R η
  pow : η ^ r - 1 ∈ m
  lower : ∀ i : ℕ, 0 < i → i < r → η ^ i - 1 ∉ m

def knot (R : Span F) (x y z : F) (d : ℕ) : Span F :=
  R * (⌜x⌝ + ⌜y⌝ + ⌜z ^ d⌝)

/-- Local equation with a specified initial form; weights d,d,1. -/
structure Petal (R m : Span F) (x y z : F) (d r : ℕ) : Prop where
  dp : 0 < d
  big : 1 < r
  tame : (r : F) ∉ m
  ne : m ≠ 0
  gen : m = R * (⌜x⌝ + ⌜y⌝ + ⌜z⌝)
  relation : ∃ a b, UnitAt R a ∧ UnitAt R b ∧
    y ^ r - a * x ^ r - b * z ^ (d * r) ∈ m * knot R x y z d ^ r
  split : ∀ a ∈ R, ∀ k : ℕ, 0 < k → ∃ b ∈ R, a - b ^ k ∈ m

/-- Action fixes residue, on leading terms scales by weights times a rotation on y. -/
structure Spin (R m : Span F) (x y z : F) (d : ℕ) (σ : F ≃+* F) (ξ η : F) : Prop where
  unit : UnitAt R ξ
  inertia : ∀ a ∈ R, σ a - a ∈ m
  onX : σ x - ξ ^ d * x ∈ m * knot R x y z d
  onY : σ y - η * ξ ^ d * y ∈ m * knot R x y z d
  onZ : σ z - ξ * z ∈ m ^ 2

class MicAPI (F : Type*) [Field F] : Prop where
  regular {S K R m} {x y : F} {n f} :
    Sheet S K R m → m = R * (⌜x⌝ + ⌜y⌝) →
    0 < n → CutRoot S K n f → Cartier K R n f
  scalar {S K R m} {x y z : F} {d r σ ξ} {n : ℕ} {f} :
    Sheet S K R m → Petal R m x y z d r → Spin R m x y z d σ ξ 1 →
    (∃ η, Spoke R m r η) → (n : F) ∉ m →
    CutRoot S K n f → CutRoot S K n (σ f) →
    Cartier K R n (σ f / f)
  norm {S K R m} {x y z : F} {d r σ ξ η} {n : ℕ} {f} :
    Sheet S K R m → Petal R m x y z d r → Spin R m x y z d σ ξ η →
    Spoke R m r η → (n : F) ∉ m →
    (∀ i : ℕ, CutRoot S K n ((σ ^ i) f)) →
    Cartier K R n (∏ i ∈ Finset.range r, (σ ^ i) f)

end OAI.NumberTheory.RankCircuits.XL.Silk
