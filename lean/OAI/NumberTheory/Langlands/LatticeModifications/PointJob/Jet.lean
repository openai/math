module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Point jets

Interfaces for Paper 4 §51 and Paper 5 pulse sensors. `JetCert` is the recession cut
certificate at speed ultrafilter `U` on some aperture `v`; `Strong` gives additional
coverage in individual-sample units through arbitrarily large widths (chosen at each raw
index).

The `Full` hypothesis here is only a weak form (deep lower estimate on final prefixes)
of full point aperture. It suffices for uniqueness.

Orientation is the dual library, i.e. larger aperture means *larger* jet cut. A
displacement offer of height `v*D` realized through that width is the reduction of an
individual sample rectangle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter Topology

/-- The raw input. We assume boxes already restricted to the plaques in question. -/
structure PointJob {I : Type*} (C : I → Ac.{0}) [GenericSeed.{0}]
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (V : ∀ i, FB (C i)) where
  /-- Raw rectangle rank unit. -/
  mass : I → ℝ
  /-- Scanner-normalized global unit. -/
  unit : I → ℝ
  /-- Raw offers at depth parameter D (they are paid for at aperture × D). -/
  box : ∀ i, ℝ → Set (Sb (gen _ (V i)))
  /-- Expected rank at aperture v (typically plaque density × simplex volume). -/
  r : ℝ → ℝ

namespace PointJob

open CategoryTheory.Langlands

section
variable [GenericSeed.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : FB C}

/-- One full-height displacement from a finite budget of offers. -/
def bid (h : ℝ) (S : Finset (Sb (gen C V))) : Sb (win h V) :=
  S.sup (genRed h)

end

variable {I : Type*} [GenericSeed.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {V : ∀ i, FB (C i)}

variable (P : PointJob C V)

/-- A budget-B array offered at aperture × D. -/
def Offers (i : I) (D B : ℝ) (S : Finset (Sb (gen _ (V i)))) : Prop :=
  (S : Set _) ⊆ P.box i D ∧ S.card * P.mass i ≤ B * P.unit i

variable (U : UFrame I) (v : ℝ) (K : ∀ i, Sb (gen _ (V i)))

def Positive : Prop :=
  ∀ᶠ i in U.f, 0 < P.mass i ∧ 0 < P.unit i

/-- Individual coverage at deep displacements (small unit here). -/
def Strong : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ᶠ D in atTop, ∀ s ∈ P.box i D,
    gap (genRed (v*D) s) (genRed _ (K i)) ≤ ε * P.mass i * D

/-- Coverage consumed by uniqueness (large unit here). -/
def Deep : Prop :=
  ∀ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ᶠ D in atTop, ∀ S, P.Offers i D B S →
    gap (bid (v*D) S) (genRed _ (K i)) ≤ ε * P.unit i * D

/-- Rank budget `r v+η`. -/
def Small (η : ℝ := 0) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in U.f, rk (K i) ≤ (P.r v + η + ε) * P.unit i

/-- Coverage through all widths; D bounded below or growing, measured here in large units.
Allows an optional tolerance η (in the same units as degree). -/
def Captures (η : ℝ := 0) : Prop :=
  ∀ b > (0:ℝ), ∀ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ D ≥ b, ∀ S, P.Offers i D B S →
    gap (bid (v*D) S) (genRed _ (K i)) ≤ (η*v + ε) * P.unit i * D

/-- Exact prefix jet through apertures in full range, single aperture. -/
structure JetCert : Prop where
  rank : Tendsto (fun i => rk (K i) / P.unit i) U.f (𝓝 (P.r v))
  captures : P.Captures U v K 0

/-- A consequence of the full point pressure profile. -/
def Full : Prop :=
  ∀ ε > (0:ℝ), ∃ b > 0, b ≤ v ∧ ∃ B > 0, ∀ᶠ i in U.f, ∀ᶠ D in atTop, ∃ S, P.Offers i D B S ∧
    (P.r v - ε) * P.unit i * b * D ≤ rk (bid (v*D) S ⊓ (tau (b*D) _).ker)

/-- Directed rank bound, in scanner units. Default η=0 means near inclusion. -/
def Near (L : ∀ i, Sb (gen _ (V i))) (η : ℝ := 0) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in U.f, gap (K i) (L i) ≤ (η + ε) * P.unit i
