module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Root
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Promise
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Venue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate

/-!
# Price guarantees

Offers of tickets for an enlargement of the local field, at every strict-cutoff
cluster. Used several times for the same enlarged field.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

variable {p : ℕ} [Fact p.Prime]

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

def Frame.Offers (f : Frame p d L) (allowed : Venue p → Prop)
    (k : ℕ) (sharp : Bool) (c : ℕ) (B M : ℕ) (S : Finset (QpBar p))
    (ε η C Tmax : ℝ) (K : LExt p) (h : ℝ) : Prop :=
  ∀ (u : Post d L), Isometry u →
  ∀ (V : Venue p), allowed V →
  ∀ {I : Type} [Fintype I] (g : I → Gp p), K.Cluster c g →
  ∀ (π : K), IsUnif π →
  ∀ z, (∀ i, K.Root π (g i) (z i)) →
  ∀ σ, 0 < σ →
  ∀ T ∈ Set.Ioc 0 Tmax,
    ∃ t : Ticket (Tilt p (Cp p)) I (Fixture V d L B M),
      t.Ready h T z (fun _ ↦ K.row c) σ (f.raw V u B M ∘ g) C η
        (Probe.rate k sharp / (2 * Real.log p) + ε) g S

open scoped Topology

/-- Joint guarantees for a finite set of promised frames. -/
def Guarantees [Pricer] (p : ℕ) [Fact p.Prime] (allowed : Venue p → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] {d : ι → ℕ} {L : Type}
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (k : ℕ) (sharp : Bool) (c : ℕ), 1 < c →
  ∀ F : Finset (Frame p d L), (∀ f ∈ F, f.Promise k sharp c) →
  ∀ B : ℕ, 0 < B →
    ∃ S : Finset (QpBar p), ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∀ᶠ M : ℕ in atTop, ∀ K₀ : LExt p,
        ∃ C : ℝ, 0 < C ∧ ∀ Tmax δ : ℝ, 0 < Tmax → 0 < δ →
          ∃ K ≥ K₀, K.diff ≤ C ∧ K.tax c ≤ δ ∧ (∀ i, K.contact i ≤ δ) ∧
            ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ f ∈ F,
              f.Offers allowed k sharp c B M S ε η C Tmax K h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
