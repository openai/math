module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.LatticeModifications.UnitExchange

/-!
# A rate exchange at any station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Supply ArithmeticIntersections Arith Filter _root_.Topology

variable [HaveSys] {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable (f : Festival B P R)

/-- Nominal and literal p_A and d_A compared.
Literal rates through any stable fastest choice. -/
def Currency (l : S.Scope p) (y : ℕ → S.QuakeShape) : Prop :=
  ∀ {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges}, r.Valid U A →
    let q := f.gears S.chassis
    (∃ g, r.ActualFastest U A g) ∧
    Tendsto (fun i => r.actualMass A i / r.mass A i) U.f (𝓝 1) ∧
    ∀ g, r.ActualFastest U A g →
      Tendsto (fun i => r.finiteUnit q f.finiteSpeed A g i / r.unit q A i) U.f (𝓝 1)

variable {f} {I : Type} {U : UFrame I} {T : I → Terrain l y}
    {t : Terrain l y} {z : I → Badge → ℕ} {A : Badges}

/-- Transfer word budget and normalized lengths on the terrain. -/
theorem Currency.exchange (h : Currency f l y)
    (hr : (Terrain.land T t z).Valid U A)
    {g} (fast : (Terrain.land T t z).ActualFastest U A g) :
    let q := f.gears S.chassis
    let r := Terrain.land T t z
    UnitExchange U.f (fun i => (T i).unit q (A.withZoom (z i)))
      (fun i => (A.withZoom (z i)).mass) (r.finiteUnit q f.finiteSpeed A g) (r.actualMass A) := by
  intro q r
  simp only [Terrain.unit_withZoom, Sigils.mass_withZoom]
  exact {
    mass_pos := Eventually.of_forall (r.mass_pos A)
    unit_pos := Eventually.of_forall (r.unit_pos q A)
    mass_ratio := ⟨1, one_pos, (h hr).2.1⟩
    unit_ratio := (h hr).2.2 g fast }

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
