module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.SmallHeight
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.Index

/-!
# Orbit certificates

For fixed finite dimensions throughout. *Arithmetic estimates* §6.
`Comb` means the dyadic integral span contains low-height integer
columns spanning up to inverting 2; a strong rationality statement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix

variable {I Ω : Type} (l : Filter Ω) (k : Ω → ℝ)

/-- Extend rational scalars to ℚ₂. -/
def dyad (S : Submodule ℚ (I → ℚ)) : Submodule ℚ_[2] (I → ℚ_[2]) :=
  Submodule.span _ ((fun v i => (v i : ℚ_[2])) '' (S : Set (I → ℚ)))

/-- Column certificate. -/
def Comb (X : Ω → Set (I → ℚ_[2])) : Prop :=
  ∃ C : Ω → Matrix I I ℤ,
    SubpowerNormMatrix l k C ∧
    ∀ᶠ n in l, let M : I → I → ℚ_[2] := fun j i => C n i j
      (∀ j, M j ∈ Submodule.span ℤ_[2] (X n)) ∧
      Submodule.span ℚ_[2] (Set.range M) = Submodule.span ℚ_[2] (X n)

def IntegralAtTwo (v : I → ℚ_[2]) : Prop :=
  ∀ i, ‖v i‖ ≤ 1

def stdLattice : AddSubgroup (I → ℚ_[2]) where
  carrier := {v | IntegralAtTwo v}
  zero_mem' i := by simp
  add_mem' hv hw i := (Padic.nonarchimedean ..).trans (max_le (hv i) (hw i))
  neg_mem' {v} hv i := by simpa using hv i

/-- Dyadic span intersect dyadic lattice. -/
def overSpan (X : Set (I → ℚ_[2])) : AddSubgroup (I → ℚ_[2]) :=
  (Submodule.span ℚ_[2] X).toAddSubgroup ⊓ stdLattice

def innerSpan (X : Set (I → ℚ_[2])) : AddSubgroup (I → ℚ_[2]) :=
  (Submodule.span ℤ_[2] X).toAddSubgroup

/-- Index; mathlib convention 0 for infinite. -/
def saturationIndex (X : Set (I → ℚ_[2])) : ℕ :=
  (innerSpan X).relIndex (overSpan X)

structure Bounty [Fintype I] (X : Ω → Set (I → ℚ_[2])) : Prop where
  comb : Comb l k X
  rational : ∃ S : Ω → Submodule ℚ (I → ℚ), SubpowerHeightSpace l k S ∧
    ∀ᶠ n in l, dyad (S n) = Submodule.span ℚ_[2] (X n)
  contained : ∀ᶠ n in l, innerSpan (X n) ≤ overSpan (X n)
  finite : ∀ᶠ n in l, 0 < saturationIndex (X n)
  index : Quiet l k (fun n => (saturationIndex (X n) : ℝ))

variable [DecidableEq I] [Fintype I]

def table (Γ : Subgroup (GL I ℚ_[2])) : Set (I × I → ℚ_[2]) :=
  (fun g ij => g.val ij.1 ij.2) '' (Γ : Set (GL I ℚ_[2]))

def integralVectorOrbit (Γ : Subgroup (GL I ℚ_[2])) (e : I → ℤ) : Set (I → ℚ_[2]) :=
  (fun g => g.val *ᵥ (fun i => e i)) '' (Γ : Set (GL I ℚ_[2]))

structure MatrixCert (Γ : Ω → Subgroup (GL I ℚ_[2])) : Prop where
  mat : Bounty l k (fun n => table (Γ n))
  vec (e : Ω → I → ℤ) (he : ∀ i, Quiet l k (e · i)) :
    Bounty l k (fun n => integralVectorOrbit (Γ n) (e n))

/-- Integral group. -/
def Integral (Γ : Subgroup (GL I ℚ_[2])) : Prop :=
  ∀ g ∈ Γ, ∀ i j, ‖g.val i j‖ ≤ 1

/-- Groups related by a fixed pairing matrix over ℚ. We allow
duality (`dual = true`: P identifies V with U.dual),
and always allow a unit twist, e.g. from a Tate twist. -/
def Linked {J : Type} [DecidableEq J] [Fintype J] (dual : Bool)
    (U : Ω → Subgroup (GL I ℚ_[2])) (V : Ω → Subgroup (GL J ℚ_[2])) : Prop :=
  ∃ (P : Matrix I J ℚ) (Q : Matrix J I ℚ), P * Q = 1 ∧ Q * P = 1 ∧
    let A := P.map (algebraMap ℚ ℚ_[2])
    let relates (g : GL I ℚ_[2]) (h : GL J ℚ_[2]) : Prop :=
      ∃ c : ℚ_[2], ‖c‖ = 1 ∧ A * h.val =
        c • ((if dual then (g⁻¹).valᵀ else g.val) * A)
    ∀ᶠ n in l, (∀ g ∈ U n, ∃ h ∈ V n, relates g h) ∧
      (∀ h ∈ V n, ∃ g ∈ U n, relates g h)

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
