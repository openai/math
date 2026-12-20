module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Sect
public import OAI.NumberTheory.RankCircuits.XL.Auto.Paths

/-!
# Modular symbols
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Adelic path symbols. -/
abbrev Symb (W : Type*) [AddCommGroup W] := Sect (Paths W)

namespace Symb

open scoped OnePoint

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V]

lemma ext {s t : Symb W} (h : ∀ g x y, s g x y = t g x y) : s = t :=
  Sect.ext fun g => Paths.ext (h g)

lemma eqv (s : Symb W) (γ : QG) (g : GA) (x y : P) :
    s (irat γ * g) (γ • x) (γ • y) = s g x y := by
  rw [Sect.equiv, Paths.shift_smul]

lemma rational (s : Symb W) (γ : QG) (g : GA) (x y : P) :
    s (irat γ * g) x y = s g (γ⁻¹ • x) (γ⁻¹ • y) := by
  rw [Sect.equiv, Paths.shift_apply]

/-- Symbol constructor. -/
def of (f : GA → P → P → W)
    (chain : ∀ g x y z, f g x y + f g y z = f g x z)
    (eqv : ∀ γ g x y, f (irat γ * g) (γ • x) (γ • y) = f g x y)
    (smooth : ∀ᶠ u in 𝓝 1, ∀ g x y, f (g * u) x y = f g x y) :
    Symb W where
  toFun g := ⟨_, chain g⟩
  equivariance γ g := Paths.ext fun x y => by
    rw [Paths.shift_apply]
    simpa using eqv γ g (γ⁻¹ • x) (γ⁻¹ • y)
  smooth := smooth.mono fun _ h g => Paths.ext (h g)


@[simp] lemma of_apply (f : GA → P → P → W) (c e h) (g x y) :
    of f c e h g x y = f g x y := rfl

def push (u : W →+ V) : Symb W →+ Symb V where
  toFun := Sect.map (Paths.map u) (by intros; rfl)
  map_zero' := Sect.ext fun _ => map_zero (Paths.map u)
  map_add' _ _ := Sect.ext fun _ => map_add (Paths.map u) _ _

@[simp] lemma push_apply (u : W →+ V) (s : Symb W) (g x y) :
    push u s g x y = u (s g x y) := rfl

lemma push_shift (u : W →+ V) (a : GA) (s : Symb W) :
    push u (a • s) = a • push u s := rfl

variable {R : Type*} [Semiring R] [Module R W] [Module R V]

def pushL (u : W →ₗ[R] V) : Symb W →ₗ[R] Symb V :=
  Sect.mapL (Paths.mapL u) (by intros; rfl)

@[simp] lemma pushL_apply (u : W →ₗ[R] V) (s : Symb W) (g x y) :
    pushL u s g x y = u (s g x y) := rfl

lemma pushL_shift (u : W →ₗ[R] V) (a : GA) (s : Symb W) :
    pushL u (a • s) = a • pushL u s := rfl

variable (R) in
def value (g : GA) (x y : P) : Symb W →ₗ[R] W where
  toFun s := s g x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma value_apply (g x y) (s : Symb W) : value R g x y s = s g x y := rfl

end Symb

end OAI.NumberTheory.RankCircuits.XL.Auto
