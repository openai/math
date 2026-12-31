module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Calibrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.LocalPay

/-!
Caller contract for sharpness and Era year archives.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
universe u

section
variable
  {I : Type u} {U : UFrame I} (v : Viewport U)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι F : Type} [Fintype ι] [Zero F] [Preorder F]

/-- Supply-side conditions on the growing family to test sharpness. -/
structure Rises (K : Set (ι → ℝ)) (δ : F → ℝ)
    (X : ℕ → Aerial C) (D : ∀ n, Chart ι F ((X n).Pic v))
    (c mag base : ℝ) : Prop where
  coarse : 0 ≤ c
  mag_ge : 1 ≤ mag
  tidy n : Tidy (wing K) δ (D n)
  soft n : SoftCap K (D n 0) c
  grows {n m} : n ≤ m → LocalPay K (D n) (D m) 0
  adds {z g} : CardZone mag K z g →
    ∀ (i : ι) (a : ℝ), 0 < a → ∀ w, a*base < w → ∀ n,
      ∃ m, LocalPay (Metric.closedBall z g) (D n) (D m) (fun y => w + a * y i)

/-- Single-rack conditions, allowing a new appender for each tariff. -/
structure Admits (K : Set (ι → ℝ)) (δ : F → ℝ)
    (X : Aerial C) (D : Chart ι F (X.Pic v)) (c mag base : ℝ) : Prop where
  nonneg : 0 ≤ c
  tidy : Tidy (wing K) δ D
  soft : SoftCap K (D 0) c
  adds {z g} : CardZone mag K z g →
    ∀ (i : ι) (a : ℝ), 0 < a → ∀ w, a*base < w →
      ∃ (Y : Aerial C) (E : Chart ι F (Y.Pic v)),
        Tidy (wing K) δ E ∧ SoftCap K (E 0) c ∧ LocalPay K D E 0 ∧
        LocalPay (Metric.closedBall z g) D E (fun y => w + a * y i)

/-- Era year conditions (give pages in final year coordinates). -/
structure EraMoney {J : Type} (V : UFrame J) (P : Depot J)
    (K : Set (ι → ℝ)) (δ : F → ℝ) (X : Aerial C)
    (D : ∀ j, P.racks j → Chart ι F (X.Pic v))
    (mass base : ∀ j, P.racks j → ℝ) (mag c : ℝ) : Prop where
  mag_ge : 1 ≤ mag
  admits : ∀ᶠ j in V.f, ∀ r, Admits v K δ X (D j r) (mass j r) mag (base j r)
  free (ε : ℝ) : 0 < ε → ∀ᶠ j in V.f, ∀ r, base j r ≤ ε
  total : Tendsto (fun j => ∑ r, mass j r) V.f (𝓝 c)
  anchor : 0 < c → ∃ z ∈ K, ∀ h > 0, ∀ ε > 0, ∀ᶠ j in V.f, ∀ r,
    mass j r * simplexCall z h - ε * mass j r ≤ rk (D j r 0 z h)
end

class PriceAPI : Prop where
  sharp
    {I : Type u} {U : UFrame I} {v : Viewport U}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [Serre.Available.{u}]
    {ι F : Type} [Fintype ι] [Zero F] [Preorder F]
    {K : Set (ι → ℝ)} {δ : F → ℝ} {X : ℕ → Aerial C}
    {D : ∀ n, Chart ι F ((X n).Pic v)} {c mag base claim : ℝ} :
    GoodCone K → (∀ s, 0 ≤ δ s) → Rises v K δ X D c mag base →
    0 ≤ claim → Calibrated v K δ X D claim →
    ∀ n, SoftCap (wing K) (D n 0) claim

  era
    {I : Type u} {U : UFrame I} {v : Viewport U}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [Serre.Available.{u}]
    {ι F : Type} [Fintype ι] [Zero F] [SemilatticeInf F]
    {J : Type} {V : UFrame J} {P : Depot J}
    {K : Set (ι → ℝ)} {δ : F → ℝ} {X : Aerial C}
    {D : ∀ j, P.racks j → Chart ι F (X.Pic v)}
    {mass base : ∀ j, P.racks j → ℝ} {mag c : ℝ} :
    GoodCone K → (∀ s, 0 ≤ δ s) → EraMoney v V P K δ X D mass base mag c →
    ∃ D', ClearChart K δ D' c ∧ (ordinary V P v X).Binds (wing K) D D'

  scale
    {I : Type u} {U : UFrame I} {v : Viewport U}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [Serre.Available.{u}]
    {ι F : Type} [Fintype ι] [Zero F] [Preorder F]
    {K : Set (ι → ℝ)} {δ : F → ℝ} {X : Aerial C}
    {D : Chart ι F (X.Pic v)} {c mag base r : ℝ} :
    GoodCone K → Admits v K δ X D c mag base → 0 < r →
    Admits v K δ X (fun s z => D s (r • z)) (c / r ^ Fintype.card ι) mag (base/r)

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
