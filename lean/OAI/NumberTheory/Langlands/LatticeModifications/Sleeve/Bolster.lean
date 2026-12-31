module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press

/-!
# Bolstered previewing
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

section

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}


variable {H : Heart} {K : Type} (B : Bourse x y H K)

/-- Two-pose capacity test on the second bumps. -/
def PairCap (s : PIT.Station I) (h : ℚ) (L : YawPair x y) (d : Bool → ℚ)
    (a : Bool) (w : Qty) (u u' : ℚ) (δ ε : ℝ) :=
  ∀ {A m E c}, Slot s A m w E c →
    (len _).sb (streak B h (L.seat a w (u+2*d a)) w (.word A E) ⊔
      streak B h (L.seat (!a) w (u'+2*d (!a))) w (.word A E)) ≤ c * δ + ε*c

end

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

namespace Boost

variable (m : Boost P) (J : UFrame ℕ) (b : Slate r)

/-- Auxiliary voucher test: in particular about the spindle, not the boosters' rounds. -/
abbrev Season (a : Bool) (x : Qty) (u : ℚ) (t : ℕ → Baton M) :=
  ∀ᶠ i in J.f, Recess (b.side a).d (m.D r i a) x (m.axis i a u) (t i)

variable [Serre.Available.{0}]

/-- Preview strengthening giving a stock criterion for all courts.
(Helpful for coordinating the same offerings across different runs.) -/
structure Bolster (recipe : Recipe r.U r.bare.lamp (Worth.Mask S)) : Prop
    extends Preview (b.plan recipe) J where
  stock {a x u} : (b.side a).turn x u → ∃ t,
    (b.side a).Offers J x u t ∧ m.Season J b a x u t
  courts {a x u} : (b.side a).turn x u → ∀ t,
    m.Season J b a x u t → (b.plan recipe).Courts J a x u t

variable {e : Staff M}

def Capped (c : Census) (g : Sovereign) (h : ℚ) (w : Printshop r e)
    (z : Worth.Mask S) (a : Bool) (x : Qty) (u u' : ℚ) (δ : ℝ) :=
  ∀ ε, 0 < ε → ∀ᶠ i in J.f, ∀ o : m.RoundAt i z, m.choose o → o.j.Valid c g →
    Stands h w o a x u → Stands h w o (!a) x u' →
    PairCap (w o.j).B (r.station P.F) h (o.yaw r e) (m.d i) a x u u' δ ε

/-- A fresh booster may be used for each pair capacity test. -/
def Caps (sh : Shades r.lamp r.bare.lamp)
    (c : Census) (g : Sovereign) (h : ℚ) (w : Printshop r e) :=
  ∀ {z a x u u' δ}, b.lease a x u → b.lease (!a) x u' → b.allow a x u u' z δ →
    (¬Thick z → 0 ≤ δ) ∧ (Thick z → ∃ m : Boost P, m.Warm J b sh ∧ m.Staged J c g ∧
      m.Poised J b c g h w ∧ m.Capped J c g h w z a x u u' δ)
