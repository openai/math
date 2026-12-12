module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Core
public import OAI.NumberTheory.Transcendence.Shared.Grid.Disk

/-!
# A grid for the center

One-cell grid interface for EP transport, modeled on R §§4–6.

The central register has a finite residue label ("pad") and a single polynomial
register for a scalar reading. At the reference comparison it is a grid: residue
vectors; central steps realize translations of this grid, up to low rank. At a
terminal comparison violating transversality, it collapses onto multiple copies:
after a basis change, central steps approximately diagonalize with multiplicity.
No norm bound on the terminal basis change is required here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Filter Matrix MatrixApprox
open scoped Kronecker

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] {ℓ : Nat.Primes}

structure Center (S : Scale ℓ) (ι : Type) where
  m : ℕ
  pos : 0 < m
  Pad : Type
  [group : AddCommGroup Pad]
  [fin : Fintype Pad]
  [dec : DecidableEq Pad]
  pad : (ι → ZMod S.N) →+ Pad

attribute [instance] Center.group Center.fin Center.dec

variable {ι : Type} {S : Scale ℓ}

namespace Center
variable (c : Center S ι)

instance : NeZero c.m := ⟨c.pos.ne'⟩

abbrev State := Fin c.m × c.Pad

/-- A central translation. -/
def shift {R : Type*} [CommSemiring R] (z : R) (d : c.Pad) :
    Matrix c.State c.State R :=
  Grid.shift c.m z ⊗ₖ basisMap R (· + d)

section
variable {R R' : Type*} [CommSemiring R] [CommSemiring R']

theorem shift_apply (z : R) (d : c.Pad) (i j : c.State) :
    c.shift z d i j =
      if i.2 = j.2 + d then i.1.val.choose j.1.val * z ^ (i.1.val - j.1.val) else 0 := by
  simp [shift, basisMap_apply, Grid.shift_apply]

@[simp] theorem shift_zero : c.shift (0 : R) 0 = 1 := by
  have : (· + 0 : c.Pad → c.Pad) = id := funext fun _ => add_zero _
  rw [shift, Grid.shift, translateMat_zero, transpose_one, this, basisMap_id, one_kronecker_one]

theorem shift_mul (z₁ : R) (d₁ : c.Pad) (z₂ : R) (d₂ : c.Pad) :
    c.shift z₁ d₁ * c.shift z₂ d₂ = c.shift (z₁ + z₂) (d₁ + d₂) := by
  have : (· + d₁) ∘ (· + d₂) = (· + (d₁ + d₂)) :=
    funext fun i => by rw [Function.comp_apply, add_assoc, add_comm d₁]
  unfold shift Grid.shift
  rw [← mul_kronecker_mul, ← transpose_mul, translateMat_mul le_rfl,
    add_comm z₂, ← basisMap_comp, this]

theorem map_shift (f : R →+* R') (z : R) (d : c.Pad) :
    (c.shift z d).map f = c.shift (f z) d := by
  ext i j
  simp [shift_apply, apply_ite f]

end

variable [DecidableEq ι] [Fintype ι]

/-- Reference grid: shift labels are residues. -/
def Reference (X : Pair K p ι) (α : ι → ℂ) (ε : ℝ) : Prop :=
  ∃ g : Coord c.State (ι → ZMod S.N) ℂ,
    g.Small ((S.s : ℝ) ^ S.a) ∧
    ∀ v : ι → ℤ, (∀ i, (v i).natAbs ≤ S.s ^ (S.L - 1)) →
      RankErr ε
        (g.symm.change g.symm
          (c.shift (α ⬝ᵥ (X.left.P.val *ᵥ ivec ℂ v)) (c.pad (ivec _ v))))
        (basisMap ℂ (· + ivec _ v))

/-- Terminal grid: diagonalize with copies. -/
def Terminal (X : Pair K p ι) (δ σ : GK K) (β : ι → ℂ) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (J P : Type) (_ : Fintype J) (_ : Fintype P) (_ : DecidableEq J) (_ : DecidableEq P)
    (g : Coord c.State (J × P) ℂ),
    S.s ^ T ≤ Fintype.card P ∧
      ∀ v : ι → ℤ, (∀ i, (v i).natAbs ≤ S.s ^ (S.L - 1)) →
        ∃ w : J → ℂ, RankErr ε
          (g.symm.change g.symm
            (c.shift (β ⬝ᵥ (X.right.P.val *ᵥ ivec ℂ v))
              (c.pad (((X.passMod ℓ S.level δ σ)⁻¹).val *ᵥ ivec _ v))))
          (diagonal (w ∘ Prod.fst))

theorem Reference.card {c : Center S ι} {X : Pair K p ι} {α : ι → ℂ} {ε : ℝ}
    (h : c.Reference X α ε) : Fintype.card c.State = S.N ^ Fintype.card ι := by
  obtain ⟨g, -⟩ := h
  rw [g.card, Fintype.card_fun, ZMod.card]

end Center

variable [DecidableEq ι] [Fintype ι]

/-- Grids with the terminal guarantee at all passages violating transversality. -/
def HasCenter (S : Scale ℓ) (X : Pair K p ι) (α : ι → ℂ)
    (C W : Submodule ℚ (ι → ℚ)) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ c : Center S ι, c.m ≤ S.s ^ (T * Fintype.card ι) ∧
    c.Reference X α ε ∧
    ∀ (δ σ : GK K) (β : ι → ℂ),
      ¬ Transverse ℓ C W (X.pass ℓ δ σ) →
      LinearMap.ker (row X.right β) = W →
      c.Terminal X δ σ β T ε

/-- Grid supply. -/
def CenterSupply : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    (ι : Type) [DecidableEq ι] [Fintype ι]
    (X : Pair K p ι) (α : ι → ℂ) (C W : Submodule ℚ (ι → ℚ)),
    Set.InjOn (row X.left α) C → Sep (row X.left α) →
    ∀ (ℓ : Nat.Primes) (T a B L : ℕ),
      T ≤ L → 0 < L → T * Fintype.card ι < a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        HasCenter (⟨a, B, L, k⟩ : Scale ℓ) X α C W T ε

end OAI.NumberTheory.Transcendence.Exponential.Transport
