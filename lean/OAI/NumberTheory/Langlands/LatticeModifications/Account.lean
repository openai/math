module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Capital
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Conductive

/-!
# Era ticket accounting

At an eligible Stay in an actual kiosk. Units yr:
one marker unit = terrain unit times fuel ribbon.
Compare high plates on any two ribbons. The yaw-zero
normalization of opals is essential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

namespace Costume

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s' : Script} (x : Costume E s')

lemma gap_cost (v : x.View) {X : (x.lamp v).C} (u w : Sb X) :
    (x.lamp v).ν (u.defect w) = gap u w := by
  let p := x.lamp v
  -- As in PIT/CostGap.
  have value (Z : p.C) : p.ν Z = len _ Z := by
    have dp : p.deep Z = ⊥ := by
      change (0 : Mor Z Z).range = ⊥
      simp
    rw [Lamp.ν, show p.factor = 1 from rfl, dp, one_mul]
    simpa using (len _).sb_add_quot (⊥ : Sb Z)
  -- As in Custodian/Calendar/Refill.
  apply (value _).trans
  have t := (len _).sb_push_add w.proj u
  rw [Sb.ker_proj] at t
  exact eq_sub_of_add_eq t

end Costume


variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
namespace Place.Actual.Warranty

variable (h)
abbrev tailor := (m.issuer h.polished).tailor

lemma capital [PrintedKit] : KH.Capital h.tailor s where
  ready := h.ready
  official := h.official
  conductive := (m.issuer _).conductive
  staffed := h.charter.staffed _
  written := PrintedKit.written (h.charter.key _).shiny.toReady

end Place.Actual.Warranty

namespace KH.Permit
variable [Serre.Available.{0}] {D : Daylight S} {c : Census} (z : Permit D c h)
include z

lemma plate_warm : h.plate.Warm (B.fuel S) := h.fuel.symm ▸ z.warm


end KH.Permit

namespace KH

namespace Stay
variable (v : Stay h.plate U y)

abbrev brow (e : I → ℝ) (o : I → Ribbon m.outpost S) (c : ℚ) :=
  XP.brow (h.narrow e o) v.r c

lemma quote (e : I → ℝ) (P Q : PIT.Plate ((h.plate.film.years e).lamp v.r))
    (A n i) :
    plateQuote v.sta P Q A n i = gap (P i (A i)) (Q i (A i)) / v.sta.unit n i :=
  congrArg (· / _) (h.plate.actor.gap_cost (h.plate.views e i) _ _)

/-- The word in the actual shop year's gear, with possibly different
physical sigil than the one in the deck. On relevant years they agree. -/
abbrev actualWord (A : I → Tokens) (i) := word (v.r i) (A i)

/-- Width of the year in raw terrain units. -/
abbrev billUnit (i) (w : Sigils) := (v.T i).unit B.gears w

/-- Ticket recorded in the plan on each sigil. -/
abbrev plan (i : I) (w) : m.outpost.Cuts S w := (v.r i).plan w

/-- Pricing certificate for a year. -/
structure Charges (A : I → Tokens) (n : I → Marker) (i : I) : Prop where
  sound : (v.r i).Sound
  valid : A i ⊆ (v.r i).tray.kit.tokens
  plain : (A i).Plain
  agree : v.actualWord A i = v.letters A i
  inhabited : (v.actualWord A i).Nonempty
  unit : v.sta.unit n i = (B.fuel S).ribbon (v.actualWord A i) *
    v.billUnit i (v.actualWord A i)


end Stay

variable {A : I → Tokens} {n : I → Marker}

namespace Permit

variable [Serre.Available.{0}] {D : Daylight S} {c : Census} (z : Permit D c h)
include z

lemma charges [SprintKit] {v : Stay h.plate U y} {x b}
    (a : Tier v.d v.g b x A n) :
    ∀ᶠ i in U.f, v.Charges A n i := by
  filter_upwards [v.sound,a.allowed.valid,a.plain,v.kit,v.word_marker (A := A),
    v.valid_letters a.load a.white,v.unit z.plate_warm z.dim rfl a]
    with i s sub pl k f e u
  change A i ⊆ (v.d.kit i).tokens at sub
  rw [← k] at sub
  rw [← f] at u
  change v.actualWord A i = v.letters A i at f
  exact ⟨s,sub,pl,f,f.symm ▸ e,u⟩

end Permit

namespace Stay.Charges

variable {v : Stay h.plate U y} {i : I} (g : v.Charges A n i)
include g

lemma fare_pos : 0 < v.sta.unit n i :=
  g.unit ▸ mul_pos ((B.fuel S).ribbon_pos _) ((v.T i).unit_pos ..)

lemma gem {o : Ribbon m.outpost S} {b : ℚ} (zero : b = 0 → ∀ w, o 0 w = ⊥) :
    Backdrop.Opals.gem (B := B) (S := S) (W := m.outpost.sys) o b (v.actualWord A i) = o b (v.actualWord A i) := by
  by_cases e : b = 0
  · subst b
    rw [zero rfl, Backdrop.Opals.gem_zero]
  · exact ite_eq_right (not_or.mpr ⟨e,g.inhabited.ne_empty⟩)


lemma normalize (x : ℝ) :
    (x * (B.fuel S).ribbon (v.actualWord A i)) / v.sta.unit n i =
      x / v.billUnit i (v.actualWord A i) := by
  rw [g.unit, mul_comm x, mul_div_mul_left _ _ ((B.fuel S).ribbon_pos _).ne']

variable [PrintedKit] {o o' : I → Ribbon m.outpost S} {c c' : ℚ}

lemma compare (e : I → ℝ)
    (zero : c = 0 → ∀ w, o i 0 w = ⊥) (zero' : c' = 0 → ∀ w, o' i 0 w = ⊥) :
    plateQuote v.sta (v.brow e o c) (v.brow e o' c') A n i ≤
      gap (o' i c' (v.letters A i)) (o i c (v.letters A i)) /
        v.billUnit i (v.letters A i) := by
  rw [v.quote, ← g.agree, ← g.normalize]
  apply div_le_div_of_nonneg_right _ g.fare_pos.le
  have d := h.capital.high_gap_le (h.plate.views e i) (o i) g.sound g.valid g.plain (o' i) c c'
  erw [g.gem zero, g.gem zero'] at d
  exact d


lemma fare_compare (e : I → ℝ)
    (zero : c = 0 → ∀ w, o i 0 w = ⊥) :
    |plateQuote v.sta ⊤ (v.brow e o c) A n i -
       rk (o i c (v.letters A i)) / v.billUnit i (v.letters A i)| ≤
      gap (o i c (v.letters A i)) (v.plan i (v.letters A i)) /
        v.billUnit i (v.letters A i) := by
  rw [v.quote, ← g.agree, ← g.normalize, ← g.normalize, ← sub_div,
      abs_div, abs_of_pos g.fare_pos]
  apply div_le_div_of_nonneg_right _ g.fare_pos.le
  have d := h.capital.high_fare (h.plate.views e i) (o i) g.sound g.valid g.plain c
  erw [g.gem zero] at d
  exact d

end Stay.Charges

namespace Permit

variable [Serre.Available.{0}] [SprintKit] [PrintedKit]
  {D : Daylight S} {c : Census} (z : Permit D c h)
include z

lemma quoin (v : Stay h.plate U y) (e : I → ℝ)
    {ra rb : I → Ribbon m.outpost S} {x a b}
    (j : Ahead v.d v.T v.g ra rb x a b) :
    XP.Quoin (h.narrow e rb) (h.narrow e ra) U v.g v.r x b a := by
  intro A n t
  change Tendsto (plateQuote v.sta (v.brow e rb b) (v.brow e ra a) A n) _ _
  have ae := z.charges (v.tier t)
  apply squeeze_zero' ?_ ?_ (j.2.2 (v.tier t))
  · filter_upwards [ae] with i g
    rw [v.quote]
    exact div_nonneg (gap_nonneg ..) g.fare_pos.le
  · filter_upwards [ae] with i g
    exact g.compare e (fun h => j.2.1 h i) (fun h => j.1 h i)

end Permit
end KH
end OAI.NumberTheory.Langlands.LatticeModifications
