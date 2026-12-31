module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Time

/-!
# Every beam can be cleared at this wage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Lab

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
variable {κ : TFun N f.K} {c : Seal.Mode}


/-- The wage χ enjoys uniform protection at this booth. -/
structure Protection {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {x : Hall S} (bank : Bank S) (g : Booth x) (χ : x.cat → ℂ) : Prop where
  cap : ∃ L : ℝ, 0 < L ∧ ∀ i, ‖χ i‖ ≤ L * g.price.mass i
  pay {L : ℝ} : 0 < L → (∀ i, ‖χ i‖ ≤ L * g.price.mass i) →
    Deal.CQuotes bank g χ (100 * L)

/-- Protection on every extracted band. -/
def Tally {O : Objective (f.years I) U F m}
    (g : Focus O) (χ : O.C → ℂ) : Prop :=
  ∀ {e : Spool f U} (k : Mount e g) {a : O.Scope} (u : a.Open) (r : Lens g)
    {z}, z ∈ O.L.tube →
    ∀ {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
      {band : (r.album a).Band p} {b : Budget},
      band.Fits b (O.venue.P.price z) →
      Protection (f.bank U) ((k.setup r u).booth band b (O.venue.P.price z)) χ

/-- Tally for all bare star finders at this aperture. -/
def Counts (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c : Seal.Mode)
    (χ : (f.bare U F m c).C → ℂ) : Prop :=
  ∀ b : StarFinder f U F m c, Tally b.focus χ

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
