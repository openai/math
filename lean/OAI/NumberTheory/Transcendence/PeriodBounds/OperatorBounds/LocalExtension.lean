module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResidueField

/-!
# Clause about extending the local argument (§7.2, *p-adic Schanuel*)

Contextually for sequence ultrafilters, free. See `LocalUltralimit` for the
uniform representation by a valued field on ℂ, extending C_p.
Here we also record a version for larger index sets: price and valued
field globally, cloud metrics locally on every chart (cofinal
family of subfields). Credits as `LocalUltralimit`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Tensor OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Cardinal Filter Topology

variable {p : ℕ} [Fact p.Prime] {J : Type} {u : Ultrafilter J}
    {F : Type} [Field F] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F]

/-- Explicit representation laws. -/
structure BoundedUltralimit (m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel F (fun _ => ℂ_[p]) u)
    (ι : ℂ_[p] →+* F) : Prop where
  const (z : ℂ_[p]) : m.R (ι z) (fun _ => z)
  value (z : ℂ_[p]) : ν (ι z) = ‖z‖
  domain {x} : (∃ a, m.R a x) ↔ ∃ r, ∀ᶠ j in u, ‖x j‖ ≤ r
  bounded (a : F) : ∃ x, m.R a x ∧ ∀ j, ‖x j‖ ≤ ν a + 1
  eq_iff {a b x y} (hx : m.R a x) (hy : m.R b y) :
    a = b ↔ Tendsto (fun j => ‖x j - y j‖) u (𝓝 0)
  inverse {a x} (ha : a ≠ 0) (h : m.R a x) :
    m.R a⁻¹ (fun j => (x j)⁻¹) ∧ ∀ᶠ j in u, x j ≠ 0
  price {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : J → X → ℂ_[p]) (a : X → F)
    (h : ∀ i, m.R (a i) (fun j => x j i)) :
      Tendsto (fun j => P.ρ L (x j)) u (𝓝 ((m.price fun _ => P).ρ L a))
  lower {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (a : X → F) (i : X) :
      ν (a i) ^ t ≤ (m.price fun _ => P).ρ L a

/-- Capacity for the local cloud: realize coefficient calculations on
sets of size at most continuum on one valued subfield (specified
here as a DenseValueField together with embedding `j` into F). -/
def RealizableSubset (ι : ℂ_[p] →+* F) (s : Set F) : Prop :=
  ∃ (_ : HasFullValueGroup) (b : DenseValueField) (j : b.K →+* F),
    s ⊆ Set.range j ∧ Set.range ι ⊆ Set.range j ∧
    (∀ x, ν (j x) = ν x.val) ∧
    ∀ {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t), ∃ Q : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ t,
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → b.K),
        Q.ρ L (Subtype.val ∘ x) = P.ρ L (j ∘ x)

/-- Rafts cover F, and indeed suffice one at a time on the stated sets
(e.g., any countable data). Such capacity also suffices for the
union of continuum-many chart supports. -/
def LocalExtensionProperty (p : ℕ) [Fact p.Prime] {J : Type} (u : Ultrafilter J) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F)
    (m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel F (fun _ => ℂ_[p]) u) (ι : ℂ_[p] →+* F),
    BoundedUltralimit m ι ∧
    (∀ s : Set F, #s ≤ 𝔠 → RealizableSubset ι s) ∧
    (∀ {I : Type}, #I ≤ 𝔠 → ∀ s : I → Set F, (∀ i, RealizableSubset ι (s i)) → RealizableSubset ι (⋃ i, s i)) ∧
    (Countable J → RealizableSubset ι Set.univ)

def LocalUltralimitTheory : Prop :=
  SamplingBound ∧
  (∀ {p} [Fact p.Prime] [HasFullValueGroup] {J : Type} {u : Ultrafilter J} (D : LocalUltralimit p u),
    BoundedUltralimit D.toUltralimitPriceModel D.ι) ∧
  (∀ p [Fact p.Prime] {J : Type} (u : Ultrafilter J), LocalExtensionProperty p u)

end OAI.NumberTheory.Transcendence.PeriodBounds
