module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PartyParty
public import OAI.NumberTheory.Langlands.Price.HalfComplete

/-!
# Arctic criterion

Common hypotheses (`Watch`) and bin hypotheses (`Deposit`).
Implies existence of an exchange course with gates capable of
obtaining every deposited sample. Uses the spikes/day presentations,
not a global flux argument.

Approximate carrier version. Targets amended Winter and Rink ABI
(approximate cap).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open DG Emission Supply PIT Pair Pair.Illum Filter Rink
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

/-- Numerical geometry (on both axes). X damage profile `η * G`;
nearby trims may use a different real parameter than `η`. -/
structure Geography (W : Type) where
  reach : Qty → W
  κ : ℝ
  P : W → ℝ
  B : W → ℝ
  η : ℝ
  R : W → ℝ → ℝ
  G : W → ℝ → ℝ

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}
variable {H : Face} {wide' : Qty → Prop} {M : Type} [GeneralizedBooleanAlgebra M]
variable (x : Bare e F m c wide) (u : Paid e F m c t a pose) (y : Bare e H m c wide')
variable (d : Deal y.hall x.hall M) (g : Game u.hall y.hall M (Option F))
variable {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
variable (q : Geography W) (area : M → ℝ) (s : ℕ → ℕ)

/-- The Gate input (written out). -/
def Fires (κ : ℝ) (dim : ℕ) (w v : Qty) : Prop :=
  ∀ {J : Type} [Finite J] (c : J → ℚ), (∀ b, 0 < c b) →
    ∀ (Ω : M) (ε : ℝ), 0 < ε → ∀ᶠ n : ℚ in atTop,
      ∀ (j : J → y.Eye) (i : x.Eye),
      (∀ b, (j b).w = (n * c b) • v) → i.w = w →
      ∃ (p : Finpartition Ω) (r : M → ℝ),
        ∑ a ∈ p.parts, r a ≤ ε * (n : ℝ)^dim ∧
        ∀ a ∈ p.parts, ∃ gate : Gate (x := x.hall) i,
          len _ gate.battery = 1 ∧ len _ gate.input = κ * area a ∧
          ∑ᶠ b, rk ((y.hall.wire (j b) ◁ₐ gate.f).pull
            (amp gate.battery (d.ker (j b) i a))) ≤ r a

/-- Thrift at each point. -/
def Sponsor (m₀ : ℕ) (ψ : y.hall.cat → ℝ) : Prop :=
  ∀ z ∈ y.O.L.tube, ∃ T : ℝ, 0 < T ∧ ∀ n : ℝ, 1 ≤ n →
    ∀ Z, |ψ Z| ≤ T / n ^ m₀ * (y.O.venue.P.price (n • z)).mass Z

/-- Data at shuffle-independent X and Y. -/
structure Watch : Prop where
  lengths : AllLengths (f.A U)
  left : H.Nonempty
  right : F.Nonempty
  aperture : 0 < a
  dayX : Daytime f U F m c s
  dayY : Daytime f U H m c s
  night : Nighttime f U F m c t a s
  yaw {w} : x.allows w → u.allows w 0
  reach_add (w v) : q.reach (w + v) = q.reach w + q.reach v
  reach_smul (c : ℚ) (w) : q.reach (c • w) = (c : ℝ) • q.reach w
  total : Lead (g.m + g.m) q.κ q.P q.B
  exc : ExcLead (g.m + g.m) g.m q.κ q.R q.G
  kappa : 0 ≤ q.κ
  bare : ∃ b, d.Plays b
  game : ∃ b, g.d.Plays b
  χ : g.χ = u.O.venue.P.χ
  i : g.i = none
  axis : g.axis = fun | none => 1 | some _ => 0
  charge : IsCharge g.ψ
  direct (z) : z ∈ y.O.L.tube → (y.O.venue.P.price z).DirectComplete
  sponsor : Sponsor y g.m g.ψ
  whole (j : y.Eye) : len _ (y.hall.wire j) = q.P (q.reach j.w)
  mass (j : y.Eye) (i : x.Eye) (ω) :
    d.mass j i ω = area ω * q.B (q.reach (i.w + j.w))
  paid (j : y.Eye) (k : u.Eye) (ω) :
    g.d.mass j k ω = area ω *
      (q.B (q.reach (k.w + j.w)) - q.η * q.G (q.reach (k.w + j.w)) (u.rate k))
  pull (j : y.Eye) {i k} (σ : Slip x u i k) (ω) :
    (y.hall.wire j ◁ₐ σ.incl).pull (d.ker j i ω) = g.d.ker j k ω
  flames : ∃ w v, x.allows w ∧ H.White v ∧ (∀ i ∈ H, 0 < v i) ∧
    Fires x y d area q.κ (g.m + g.m) w v

section Sample

variable (Ω : M) (η value : ℝ)
variable {t₀ : XP.Narrow (f.years I)} {pose₀ : Qty → ℚ → Prop}
variable (core : Paid e H m c t₀ a pose₀)
variable (plus : Deal core.hall x.hall M) (shift : ℚ) (n : ℚ)

/-- Unit spectator sees precisely these paid wires, uniformly in Eye at
the specified fee. -/
def Coupon (n : ℚ) {Z} (φ : Mor Z (y.hall.w (tUnit _))) : Prop :=
  ∀ {j k} (σ : Slip y core j k), core.rate k = n →
    Party.Shows (y := y.hall) (u := j) σ.incl.range _ φ

/-- Approximate carrier comparison on a given cell, with reading at a single scale. -/
structure Sample : Prop where
  night : Nighttime f U H m c t₀ a s
  whole (k : core.Eye) :
    len _ (core.hall.wire k) = q.P (q.reach k.w) - q.η * q.R (q.reach k.w) (core.rate k)
  plays : ∃ b, plus.Plays b
  pull {j k} (σ : Slip y core j k) (i : x.Eye) (ω) :
    (σ.incl ▷ₐ x.hall.wire i).pull (d.ker j i ω) = plus.ker k i ω
  bound {i j l ω} (τ : Slip y core j l) :
    ω ≤ Ω → 0 < core.rate l → 0 < core.rate l + shift →
    maskCost ω (d.ker j i) (τ.incl ▷ₐ x.hall.wire i).range ≤
      area ω * (q.B (q.reach (i.w+j.w)) - η * q.G (q.reach (i.w+j.w)) (core.rate l))
  carrier {i k j l ω} (σ : Slip x u i k) (τ : Slip y core j l) :
    ω ≤ Ω → 0 < core.rate l → 0 < u.rate k → u.rate k = core.rate l + shift →
    2 * maskCost ω (d.ker j i)
      ((y.hall.wire j ◁ₐ σ.incl).range ⊔ (τ.incl ▷ₐ x.hall.wire i).range) -
      maskCost ω (d.ker j i) (τ.incl ▷ₐ x.hall.wire i).range ≤
      area ω * (q.B (q.reach (i.w+j.w)) - η * q.G (q.reach (i.w+j.w)) (core.rate l))
  coupon : ∃ Z, ∃ φ : Mor Z (y.hall.w (tUnit _)), Coupon y core n φ ∧
    g.ψ (y.hall.cat.unpack Z) - g.ψ (y.hall.cat.unpack (y.hall.w (tUnit _))) =
      (n : ℝ) ^ g.m * value

def Deposit : Prop :=
  ∃ pose₀ shift, ∃ v : ℝ → ℝ, Tendsto v atTop (nhds value) ∧
    ∃ᶠ n : ℚ in atTop, ∃ t₀, ∃ core : Paid e H m c t₀ a pose₀, ∃ plus,
      Sample x u y d g q area s Ω η (v n) core plus shift n

end Sample

def ForecastBound : Prop :=
  (∀ (r : ℝ), 0 < r → ∀ z, q.P (r • z) = r^(g.m+g.m) * q.P z) →
    ∃ C : ℝ, 0 < C ∧ ∀ pose₀, ∀ᶠ n : ℚ in atTop, ∀ t₀ (core : Paid e H m c t₀ a pose₀)
      Z (φ : Mor Z (y.hall.w (tUnit _))), Coupon y core n φ →
      |g.ψ (y.hall.cat.unpack Z) - g.ψ (y.hall.cat.unpack (y.hall.w (tUnit _)))|
        ≤ C * (n : ℝ)^g.m

def Outlook : Prop :=
  ∃ (J : Type) (D : Course W J),
    D.Valid g.m ∧ D.κ = q.κ ∧ (∀ Ω, Spikes g.batch D Ω (area Ω)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ Ω η value, Deposit x u y d g q area s Ω η value → |η - q.η| ≤ ε →
        ∃ c, Bin g.batch D Ω area c value ∧ D.error c ≤ δ

class ArcticLaw : Prop where
  outlook {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    {e : Spool f U} {F m c wide H wide' t a pose}
    {x : Bare e F m c wide} {u : Paid e F m c t a pose} {y : Bare e H m c wide'}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {d : Deal y.hall x.hall M} {g : Game u.hall y.hall M (Option F)}
    {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {q : Geography W} {area s} :
    Watch x u y d g q area s → Outlook x u y d g q area s
  bounded {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    {e : Spool f U} {F m c wide H wide' t a pose}
    {x : Bare e F m c wide} {u : Paid e F m c t a pose} {y : Bare e H m c wide'}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {d : Deal y.hall x.hall M} {g : Game u.hall y.hall M (Option F)}
    {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {q : Geography W} {area s} :
    Watch x u y d g q area s → ForecastBound u y g q

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
