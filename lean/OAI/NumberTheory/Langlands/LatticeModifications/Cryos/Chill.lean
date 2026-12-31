module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Time

/-!
# Price-decaying costs

Reusable admission premise for *any* extracted booth, scale-aware.
Targets the real/imaginary faster probe expansions at the grid prices.
This does not assert existence of any fitting band.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open Emission Supply PIT DG Lab Pair Illum

set_option autoImplicit false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}

/-- Price-specific decay criterion: both norm bound and cost-
controlled charge expansion via Pair quotes, on any extracted band. -/
structure Frost {O : Objective (f.years I) U F m}
    (g : Focus O) (ψ : O.C → ℂ) (z : O.ι → ℂ) (L : ℝ) : Prop where
  cap (X) : ‖ψ X‖ ≤ L * (O.venue.P.price z).mass X
  quotes {e : Spool f U} (k : Mount e g) {a : O.Scope} (u : a.Open) (r : Illum.Lens g)
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    {band : (r.album a).Band p} {b : Budget} :
    band.Fits b (O.venue.P.price z) →
    Deal.CQuotes (f.bank U) ((k.setup r u).booth band b (O.venue.P.price z))
      ψ (100 * L)

/-- Compact-scale criterion at a focus. -/
def Chill {O : Objective (f.years I) U F m}
    (g : Focus O) (ψ : O.C → ℂ) (n : ℕ) : Prop :=
  ∀ K, IsCompact K → K ⊆ O.L.tube →
    ∃ L, 0 < L ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t → Frost g ψ (t • z) (L / t^n)

lemma Chill.frost {O : Objective (f.years I) U F m}
    {g : Focus O} {ψ : O.C → ℂ} {n : ℕ} (h : Chill g ψ n) {z}
    (hz : z ∈ O.L.tube) : ∃ L, 0 < L ∧ Frost g ψ z L := by
  obtain ⟨L, Lpos, hL⟩ := h {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)
  exact ⟨L, Lpos, by simpa using hL z rfl 1 le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
