module

public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.GroupTheory.Index

/-!
# Residual motion

In place of a uniform index and independence hypothesis on Galois images as in
Paper 4's definition of a loop-presented system, one can ask for a weaker
motion property, an asymptotic Zariski density. We introduce it here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Arith.Local Matrix MvPolynomial Filter

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Asymptotic motion hypothesis. For each integral polynomial not vanishing
on G, for large primes admitting an embedding of a fixed number field, the polynomial
is residually nonvanishing somewhere on the image. -/
def Motion (G : Subgroup (GL n ℂ)) (S : Set Nat.Primes)
    {A : Type} (ρ : ↥S × A → GL n ℂ) : Prop :=
  ∀ f : MvPolynomial (n × n) ℤ, (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) →
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : S in cofinite, (K →+* ℚ_[p.val.val]) →
        ∃ σ : A, ∃ g : GL n ℤ_[p.val.val],
          GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
          IsUnit (aeval (fun ij => g.val ij.1 ij.2) f)

/-- A version of the bounded index hypothesis of Paper 4 (in coordinates for
the chosen lattice basis), *without* across-primes independence. On a tail,
the residual image contains a group of uniformly bounded index in a group
containing the points of the model. Thus in particular this holds under the
paper's hypothesis: take `ambient` the F_p-points of the spread-out group,
and `image` the residual image.

Here, as usual, we can take the spread-out model in GL given by all integral
equations. If instead using equations over ℤ[1/N], their vanishing on
model points (for p not dividing N) still follows by clearing denominators. -/
def ResidualBoundedIndex (G : Subgroup (GL n ℂ)) (S : Set Nat.Primes)
    {A : Type} (ρ : ↥S × A → GL n ℂ) : Prop :=
  ∃ d : ℕ, ∀ᶠ p : S in cofinite,
    ∃ ambient image : Subgroup (GL n (ZMod p.val.val)),
      (∀ x, IsModelPoint (G : Set (GL n ℂ)) x → x ∈ ambient) ∧
      image ≤ ambient ∧
      image.relIndex ambient ≤ d ∧
      (∀ y ∈ image, ∃ σ : A, ∃ g : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
        GeneralLinearGroup.map PadicInt.toZMod g = y)

namespace Motion

variable {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}

theorem mono_left (h : Motion G S ρ) {H : Subgroup (GL n ℂ)} (hH : H ≤ G) :
    Motion H S ρ := by
  rintro f ⟨g, hg, hfg⟩
  exact h f ⟨g, hH hg, hfg⟩

theorem mono_right (h : Motion G S ρ) {B : Type} {ρ' : ↥S × B → GL n ℂ}
    (hρ : ∀ᶠ p : S in cofinite, ∀ σ, ∃ τ, ρ' (p, τ) = ρ (p, σ)) :
    Motion G S ρ' := by
  intro f hf
  obtain ⟨K, hK, hk⟩ := h f hf
  refine ⟨K, hK, ?_⟩
  filter_upwards [hk, hρ] with p hp h'p ι
  obtain ⟨σ, g, hg, hu⟩ := hp ι
  obtain ⟨τ, hτ⟩ := h'p σ
  exact ⟨τ, g, hg.trans hτ.symm, hu⟩

theorem restrict (h : Motion G S ρ) {S' : Set Nat.Primes} (h' : S' ⊆ S) :
    Motion G S' (fun t => ρ (Set.inclusion h' t.1, t.2)) := by
  intro f hf
  obtain ⟨K, hK, hk⟩ := h f hf
  exact ⟨K, hK, (Set.inclusion_injective h').tendsto_cofinite.eventually hk⟩

end Motion

end OAI.NumberTheory.Transcendence.Groups
