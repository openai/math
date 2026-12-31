module

public import OAI.NumberTheory.Langlands.LatticeModifications.Responds
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Charter.Solstice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alias

/-!
# Issuing gates

"T" gates, P5 vert:gates variant.
Putting two sources together:

1. Smoldering for some T operation (label zero).
2. Clutching from rights, and comparison with any required T operation.

Guests still need to earn rights and smeltery service.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

set_option autoImplicit false
open LatticeModifications Lander Author Clearance
open ArithmeticShtukas Latitude Mountain
open Iris DG Supply PIT Cache Sweep Probe Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}] [MintLaw] [RoofLaw] [PricingAPI]

/-- We require **both** Charter
(via Standing) and rights for every positive aperture on a mask of positive mass.
We will use these for pricing. The conclusions of `permit`, `smolders` and gate
issuance have not been extended past the unit range. -/
structure OpenTill (a : Persona b y) (d : Dealer S) (D : Domain S.clock)
    (o : Thermo a.twin) (r : b.Streets) : Prop extends a.Standing D o where
  positive : 0 < S.clock.totalDim
  coverage : d.Coverage
  right (τ : Mountain.Task (Worth.Mask S)) : 0 < τ.a → 0 < Worth.mass τ.mask τ.mask →
    o.Right (b.crew r) U a.m (a.grant τ) τ (o.card.meter D)
  service : x.Smeltery b.H d

variable {a : Persona b y} {d : Dealer S} {D : Domain S.clock}
  {o : Thermo a.twin} {r : b.Streets}
  (h : a.OpenTill d D o r) {k : Knapsack} {τ : Mountain.Task (Worth.Mask S)}
include h

variable {bid : Bid}

lemma OpenTill.positive_access (τ : Mountain.Task (Worth.Mask S)) (pos : 0 < τ.a)
    (pm : 0 < Worth.mass τ.mask τ.mask) :
    o.Access (b.crew r) U a.m (a.grant τ) τ :=
  fun k ok => (h.right τ pos pm k ok).unlocked

lemma OpenTill.access (pτ : τ.Priced S) :
    o.Access (b.crew r) U a.m (a.grant τ) τ :=
  h.positive_access τ pτ.1.1 pτ.2

lemma OpenTill.permit (ok : k.Sound) (pτ : τ.Priced S) :
    o.Permit (b.crew r).p (fun _ => S.clock.totalDim) (k.perch (b.crew r) U a.twin a.m)
      (a.grant τ) τ :=
  Thermo.Permit.of_license (h.charter τ pτ).license ok.toFits

lemma OpenTill.smelt (ok : k.Sound) (cb : Contract d p D bid) :
    a.Smelt o (a.perch r k) bid :=
  h.service a rfl h.weathered cb _ ok.toFits.cfg

variable [CharterLaw]

lemma OpenTill.showing (ok : k.Sound) (pτ : τ.Priced S) :
    o.Showing (a.perch r k) (a.grant τ) τ :=
  ((h.charter τ pτ).hostel (h.permit ok pτ).layout).showing (h.access pτ k ok)

variable [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw] [KiteAPI]

lemma OpenTill.smolders (ok : k.Sound) (cb : Contract d p D bid)
    (pτ : τ.Priced S) (zero : τ.label = 0)
    {δ : ℝ} (pos : δ ∈ Set.Ioc (0 : ℝ) 1) (n : Hill.Narrow δ τ.mask)
    {v : ℚ} (hi : bid.threshold o.card * τ.a ≤ v) :
    let t := o.gift (a.perch r k) (a.grant τ) τ
    let X := o.dialX (a.perch r k)
    ∃ f ∈ t.T v,
      (o.card.meter D).Clutches X X f.tgt.ob τ.a v t.rate ∧
      Smolders (X := X) o.d (fun s => o.card.height s) (a.homes o (a.perch r k))
        (f.cash τ.mask) t.rate (bid.erosion o.d δ) := by
  have np : 0 ≤ τ.a := pτ.1.1.le
  have hh : o.High τ v := by
    rw [Thermo.High, zero, zero_add]
    exact (mul_le_mul_of_nonneg_right (bid.bar_lt o.card).le np).trans hi
  have ws := h.showing ok pτ
  obtain ⟨f, hf, smoke⟩ := (h.smelt ok cb).fires _ pτ zero
    (fun _ e => ws.drum e) _ pos n _ hh (Bid.threshold_pays np hi)
  refine ⟨f, hf, ?_, smoke⟩
  have st := ws.steady (h.permit ok pτ) (h.right _ pτ.1.1 pτ.2 k ok) hf
  rw [zero, Rat.cast_zero, sub_zero] at st
  exact st

variable [EnlargeLaw] [BareLaw]

theorem OpenTill.responds : a.Responds d D o r := by
  refine ⟨fun τ pτ => h.right τ pτ.1.1 pτ.2, ?_⟩
  rintro bid k cb ok τ y₀ ξ ⟨pτ, hi, δ, pos, n, rfl⟩ f hf
  let τ' := {τ with label := 0}
  have pτ' : τ'.Priced S := pτ.label _
  have hv : bid.threshold o.card * τ'.a ≤ y₀ - τ.label :=
    le_sub_iff_add_le'.mpr hi
  obtain ⟨g, hg, cl, sm⟩ := h.smolders ok cb pτ' rfl pos n hv
  have ch := h.charter τ pτ
  have peak := ch.apex (τ' := τ') (h.access pτ) ok (h.access pτ') rfl rfl
    (sub_zero (y₀ - τ.label)).symm hf hg
  apply quote_apex (ok.toFits.edge.shows ch.ready.x ch.license.fx) peak
  rw [TariffCard.bulletin, ← h.weathered.degree, ← Rat.cast_sub]
  exact sm.quote ch.rate cl

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
