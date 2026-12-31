module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inked
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedRadial
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead

/-!
# Initial lower pressure law of a fleet

Small-patch (single patch, single chip) version. Uniform along the whole
range of gauges required. Uses one worker pair besides the scanner. Compare
`box:initial` and `rates:switch` (P4). Also state the single-worker pricing law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

/-- Keep the footprint small and on certain tiers. -/
structure SeedPatch.Snug {q : l.Quake} {s : Bool} (P : SeedPatch q s)
    (n r : ℕ) (hood : Set (Offset S.n F)) : Prop where
  center (side : Bool) : (P.root.center.string side).Bounded n
  addr : ∀ g ∈ P.mask, P.root.addr g ∈ S.levels r
  span : ∀ g ∈ P.mask, ∀ g' ∈ P.mask, g⁻¹ * g' ∈ hood

namespace Fleet

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  (f : Fleet R p)

/-- Pricing by one ordinary worker. -/
def IsRadial (S : FieldSetup F) : Prop :=
  ∀ (x : Chip) {B g width : ℝ}, 0 < B → 0 < g → 0 < width →
  ∀ᶠ m in comap Micro.M atTop,
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
      D.Radial S x m B g width

/-- Small-patch law with a particular choice of neighborhood for each label tier. -/
def BriskOn (l : S.Scope p) (y : S.QuakeShape) (n : ℕ) (B : ℝ)
    (hood : ℕ → Set (Offset S.n F)) : Prop :=
  ∀ (s : Bool) (x : Chip) (k : ℕ)
    {T : Set S.clock.Color}, IsCompact T → (∀ t ∈ T, Ordered p y s t ∧ ‖t‖ ≤ B) →
  ∀ (toll : ℝ), 0 < toll →
  ∀ v ∈ y.cone (fun _ => s) p,
  ∃ j > (0 : ℝ), ∃ U ≥ (0 : ℝ), (y.Ordinary → U = 0) ∧
  ∀ {a b c ε : ℝ}, 0 < a → a < b → b < c → c < j → 0 < ε →
  ∃ budget > (0 : ℝ),
  ∀ (r : ℕ) (mask : Jordan (Offset.Haar S.n F S.b)) (scoreBound : ℝ),
  ∀ᶠ m in comap Micro.M atTop,
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
  ∀ (q : l.Quake), q.shape = y → q.Toll toll →
  ∀ (P : SeedPatch q s), P.mask = mask → P.Snug n r (hood r) →
  ∀ t ∈ T, ∀ u > U,
  ∀ (bits : TrimBits), bits.scan → bits.work k →
  ∀ (score : ℝ), |score| ≤ scoreBound →
    D.Inked (f.gears S.chassis) x m bits (fun (_ : Unit) => P) t score u v a b c ε budget

/-- Small-patch law at one scope. -/
def Brisk (l : S.Scope p) : Prop :=
  ∀ (y : S.QuakeShape) (n : ℕ) (B : ℝ),
    ∃ hood, (∀ r, hood r ∈ nhds (1 : Offset S.n F)) ∧ f.BriskOn l y n B hood

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications


namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open FieldSetup Filter

/-- Geometric supply of pin bands.
Keep an axial gap `u*g` *in addition to* any required tariff margin.
Depths are absolute; width is relative clock width, uniformly in
such clear places. -/
class Supply : Prop where
  available {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)
    (y : S.QuakeShape) (s : Bool)
    {T : Set S.clock.Color} (hk : IsCompact T)
    (ho : ∀ t ∈ T, Ordered p y s t) :
    ∃ width > (0 : ℝ),
    ∀ (n : ℕ) {B g : ℝ}, 0 < B → 0 < g →
    ∀ᶠ m in comap Micro.M atTop,
    ∀ (q : l.Quake), q.shape = y →
    ∀ c, 0 ≤ c → q.Toll c →
    ∀ {w : S.Reading} (X : q.Loupe w), X.center.Tier n →
    ∀ t ∈ T, ∀ u > 0,
    ∀ z, (∀ i, z i ≤ u*B) → y.Clear w p (p*c + u*g) z →
      Available X s t m u z (u*g) width

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
