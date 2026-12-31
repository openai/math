module

public import OAI.NumberTheory.Langlands.DSt

/-!
# Period duality: statements for Bloch–Kato

Compatibility with a cyclotomic dual pair, in the potentially semistable
and de Rham settings. The former is needed even before proving the p-adic
monodromy theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Module

section

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (i : G →* Gp p) {X Y : FRep ℚ_[p] G}

/-- A perfect pairing between X and Y with cyclotomic multiplier. -/
structure CyclotomicDuality (b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]) : Prop where
  left : Function.Bijective b
  right : Function.Bijective b.flip
  multiplier : ∀ g x y, b (X.ρ g x) (Y.ρ g y) = cycloQ _ p (i g) * b x y

end

/-- Duality for semistable periods. -/
class StDuality [PeriodRings] [PeriodRingFacts] : Prop where
  pot {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
      {i : G →* Gp p} (hi : IsOpenMap i) {X Y : FRep ℚ_[p] G}
      {b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]} (hb : CyclotomicDuality i b)
      (hx : X.PotStAdmissible i) : Y.PotStAdmissible i
  pairing {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G]
      {i : G →* Gp p} (hi : IsOpenMap i) {X Y : FRep ℚ_[p] G}
      {b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]} (hb : CyclotomicDuality i b)
      (hx : X.PotStAdmissible i) (hy : Y.PotStAdmissible i) :
    ∃ B : X.DSt i →ₗ[ℚ_[p]] Y.DSt i →ₗ[ℚ_[p]] ℚ_[p],
      Function.Bijective B ∧ Function.Bijective B.flip ∧
      (∀ x y, B (p • X.DStPhi i x) (Y.DStPhi i y) = B x y) ∧
      (∀ x y, B (X.DStN i x) y = -B x (Y.DStN i y))

/-- Filtered dimension formula for de Rham periods in duality. -/
class DRDuality [PeriodRings] : Prop where
  dimension {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
      {i : G →* Gp p} (hi : IsOpen (Set.range i)) {X Y : FRep ℚ_[p] G}
      {b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]} (hb : CyclotomicDuality i b)
      (hx : X.DRAdmissible i) (hy : Y.DRAdmissible i) :
    finrank ℚ_[p] (X.DdRFil i 0) + finrank ℚ_[p] (Y.DdRFil i 0) =
      finrank ℚ_[p] (Y.DdR i)

end OAI.NumberTheory.Langlands
