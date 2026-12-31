module

public import OAI.NumberTheory.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin

/-! # Permafrost table

Header for a rank chamber. The fee and width formulas used by recipes
here are fixed once, before selecting plaques for slots or bins. The
`x`/`y` convention is **game** order; note the opposite order for
recipe left/right. Offsets move from recipe left to recipe right. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open Supply PIT Stereo Pair.Illum

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}]

structure Table (g : Rise l Unit) (f : Starlight) (U : UFrame I) where
  rates : Rates g
  m : ℕ
  buttons : (f.years I).Buttons
  s : ℕ → ℕ
  recd : f.records I
  c : Seal.Mode
  t : Twin
  σ : Cuisine.Tide.Strait t
  recipe : Cuisine.Recipe U ((f.years I).lamp recd) (Worth.Mask S)
  a : ℚ
  area : Worth.Mask S → ℝ

abbrev actualArea (Ω : Worth.Mask S) : ℝ := (Offset.Haar S.n K S.b).real Ω

namespace Table

variable (T : Table g f U)

abbrev F := T.t.fy
abbrev G := T.t.fx
abbrev L := T.σ.left
abbrev R := T.σ.right

structure Pulse (T : Table g f U) where
  v : S.FanMap
  k : XP.Narrow (f.years I)

structure Sky where
  x : T.Pulse
  y : T.Pulse → Prop

abbrev w (r : Qty) : Width S := T.rates.reach T.t.face r

def unary (r : Qty) : ℝ := T.rates.unary (T.w r)

def fare (x : T.Pulse) (r : Qty) (z : ℚ) : ℝ :=
  T.rates.drip x.v.mass (T.w r) z

def fee (r : Qty) (Ω : Worth.Mask S) : ℝ :=
  T.area Ω * T.rates.peak (T.w r)

def price (x : T.Pulse) (r : Qty) (z : ℚ) (Ω : Worth.Mask S) : ℝ :=
  T.area Ω * (T.rates.peak (T.w r) - T.rates.debit x.v.mass (T.w r) z)

/-- Sufficient for testing carrier at a paid pair. -/
def cross (x y : T.Pulse) (_r : Qty) (z z' : ℚ) (Ω : Worth.Mask S) : Prop :=
  (∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (∀ i, γ ≤ T.rates.speed i) ∧ 1 ≤ ((z : ℝ) - z') * γ) ∧
    ∀ h ∈ closure (Ω : Set _), y.v.Slides x.v h

end Table

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
