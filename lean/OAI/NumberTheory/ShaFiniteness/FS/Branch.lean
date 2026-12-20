module

public import OAI.NumberTheory.ShaFiniteness.Op.Script
public import OAI.NumberTheory.ShaFiniteness.Flags.Gate
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

/-!
# Branches and operators for folded squares

We index horizontal places by (prime, embedding), branches by
Galois automorphisms. An embedding u together with a branch σ
determines a vertical place via the embedding u ∘ σ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Script
open OAI.NumberTheory.RankCircuits

variable (D : Script)

abbrev R := Op D.S D.K Gate

abbrev Br := Gal(D.K/ℚ)

def g : ℝ := Module.finrank ℚ D.K

theorem g_pos : 0 < D.g := Nat.cast_pos.mpr Module.finrank_pos

/-- Horizontal weights. -/
def wt (_ : FinPlace D.K) : ℝ := D.g⁻¹

theorem wt_pos (u : FinPlace D.K) : 0 < D.wt u := inv_pos.mpr D.g_pos

/-- Vertical embedding associated to a branch. -/
def emb {q : Nat.Primes} (u : FinEmb D.K q) (σ : D.Br) : FinEmb D.K q := u.comp σ

def Block {q : Nat.Primes} (u : FinEmb D.K q) (σ τ : D.Br) : Prop :=
  IsInertia u (σ * τ⁻¹)

abbrev Bop := D.Br → D.R

abbrev pow (q : Nat.Primes) (d : ℝ) : D.R := Op.qpow D.n q d

/-- Vertical operator as a branch-ring operator. -/
def lift : D.R →+* D.Bop where
  toFun T _ := T
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem lift_apply (T : D.R) (σ : D.Br) : D.lift T σ = T := rfl

/-- Idempotent for a subset of the branches. -/
def proj (s : Set D.Br) : D.Bop := s.indicator 1

def single (σ : D.Br) (T : D.R) : D.Bop := D.proj {σ} * D.lift T

namespace Bop

variable {D}

/-- Finite cost and global integrality. -/
def Good (T : D.Bop) : Prop := ∀ σ, (T σ).Good D.n

def Costs (T : D.Bop) (c : ℝ) : Prop := ∀ σ, (T σ).cost D.n ≤ c

/-- Bounded-height fractions. -/
def Rat (T : D.Bop) : Prop := ∀ σ, (T σ).Rat D.n

def Pure (T : D.Bop) : Prop := ∀ σ, (T σ).Pure

def Scalar (T : D.Bop) : Prop := ∀ σ, (T σ).Scalar

def IntegralAt (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  ∀ σ, (T σ).IntegralAt (D.emb u σ)

/-- Constant on inertia blocks. -/
def BlockConst (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  ∀ σ τ, D.Block u σ τ → T σ = T τ

def Local (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  ∀ σ, (T σ).Local (D.emb u σ)

def DivAt (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) (d : ℝ) : Prop :=
  ∀ σ, (T σ).DivAt D.n (D.emb u σ) d

end Bop
end OAI.NumberTheory.ShaFiniteness.Script
