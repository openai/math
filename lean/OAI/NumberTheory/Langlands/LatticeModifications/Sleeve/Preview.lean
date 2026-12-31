module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Baton
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Packed
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare

/-!
# Previewing a renewal sweep inside a single booster
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Cuisine
variable {I : Type} {M : Machine I}


open Keel Keel.Course

/-- One sender station (left or right) with its XP pitches. -/
structure Promoter (v : Viewer M) where
  s : PIT.Station I
  turn : Qty → ℚ → Prop
  d : ℕ
  lights : Prop := True
  aperture : ℚ
  torches : ℚ → Bool → Plate v.lamp

namespace Promoter

variable {v : Viewer M} (p : Promoter v) (J : UFrame ℕ)

abbrev st := p.s
abbrev narrow := Course.duplex p.s.F p.aperture p.torches
abbrev head := XP.head p.s.F p.aperture

/-- A stock at one pitch; earning bare if fee zero and earning
XP on flattened years if lit.
One Baton each row. No constraints on an unpaid slot.
Pitch validity not part of this structure. -/
structure Offers (w : Qty) (b : ℚ) (a : ℕ → Baton M) : Prop where
  stock : ∀ᶠ i in J.f, (a i).Stock p.s w
  bare : b = 0 → ∀ᶠ i in J.f,
    ∀ {n : ℕ}, p.d < n → ∀ {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P},
    (a i).Paid p.s w f →
      RunsFee p.s p.s.Open (bareOffice p.s.F v).duo (bareHead p.s.F) w 0
        (fun j => Op.ofStep (f j))
  flat : p.lights → ∀ {n : ℕ}, p.d < n → ∀ (t : ℕ → Stride M n),
    (∀ᶠ i in J.f, (t i).year = (fun _ => w) ∧ (a i).Paid p.s w (t i).op) →
    (Stride.flat t).Valid (station J p.s) w b ∧
    Peer.One (station J p.s) p.narrow p.head w b (Stride.flat t).op

end Promoter

variable [Serre.Available.{0}]

/-- Data for the conclusions of a booster preview.
Bool as side, `false`=left. -/
structure Plan (s : PIT.Station I) (v : Viewer M) (Z : Type) where
  side : Bool → Promoter v
  lease : Bool → Qty → ℚ → Prop
  cross : Bool → Qty → ℚ → ℚ → Z → Prop
  allow : Bool → Qty → ℚ → ℚ → Z → ℝ → Prop
  xi : Bool → Qty → ℚ → Z → ℝ
  recipe : ℕ → Recipe s.U v.lamp Z
  epic : Bool → Credit s.U v.lamp

variable {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Plan

variable (p : Plan s v Z)

def wage (i : ℕ) (a : Bool) : Wage s.U v.lamp Z where
  recipe := p.recipe i
  pose := p.lease a
  credit := some (p.epic a)

abbrev total (i) (z : Z) := (p.recipe i).total z

def actMap (i) (z : Z) (x y : Qty) {A B} (f : Tape M A B) :=
  act (p.total i z x A).β (p.total i z y B).β (mealMap s.U v.lamp f)

abbrev spot (i) (z : Z) (a : Bool) (x : Qty) (u : ℚ) (A) : Sb (p.total i z x A).obj :=
  (p.wage i a).share z x u A

variable {n : ℕ}

/-- Error bounds on a single cube. -/
structure Previewed (i) (z : Z) (a : Bool) (x : Vtx n → Qty) (u : Vtx n → ℚ)
    (B : Cuisine.Box M n) (bound : ℝ) : Prop where
  epic_edge (h t e) :
    let S := fun k => p.epic a (x k) (u k) (B.obj k)
    len _ (((mealMap s.U v.lamp (B.edge h t e)).push (S h)).defect (S t)) ≤ bound
  spot_edge (h t e) :
    let S := fun k => p.spot i z a (x k) (u k) (B.obj k)
    len _ (((p.actMap i z (x h) (x t) (B.edge h t e)).push (S h)).defect (S t)) ≤ bound
  small (k) :
    len _ (Cube.gap (fun h => (p.total i z (x h) (B.obj h)).obj)
      (fun h t e => p.actMap i z (x h) (x t) (B.edge h t e))
      (fun h => p.spot i z a (x h) (u h) (B.obj h)) (fun _ => ⊥) k) ≤ bound

/-- Earnings guarantee for an XP pitch at an epoch, varying auxiliary depth.
No errors depend on the sticker inputs themselves except through the common mass. -/
def Courts (J : UFrame ℕ) (b : Bool) (w : Qty) (r : ℚ) (l : ℕ → Baton M) :=
  ∀ {n : ℕ}, (p.side b).d < n → ∀ (z : Z) (a : Bool) (x : Vtx n → Qty) (u : Vtx n → ℚ),
    (a ≠ b → r = 0) →
    (∀ t, p.lease a (x t) (u t)) →
    (∀ h t, Edge h t → x t = x h + w ∧ u t = u h + r) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in J.f, ∀ {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P},
      (l i).Paid (p.side b).s w f →
      ∀ {A m E c}, Packed s f A m x E c →
      p.Previewed i z a x u (strideBox f A E) (ε*c)

end Plan

/-- Renewal preview: one stock earning both the unary XP fees on the
flattened years and approximate mixed fees on the individual rows;
spread estimates, and carrier estimates between the two sides. -/
structure Preview (p : Plan s v Z) (J : UFrame ℕ) : Prop where
  issues {b w r} : (p.side b).turn w r →
    ∃ l, (p.side b).Offers J w r l ∧ p.Courts J b w r l
  predicts {a x u} : p.lease a x u → ∀ z ε, 0 < ε →
    ∀ᶠ i in J.f, ∀ {A m E c}, Slot s A m x E c →
      |(len _).sb (p.spot i z a x u (.word A E)) - c * p.xi a x u z| ≤ ε*c
  carrier {a x u u'} :
    p.lease a x u → p.lease (!a) x u' → ∀ z, p.cross a x u u' z → ∀ ε, 0 < ε →
    ∀ᶠ i in J.f, ∀ {A m E c}, Slot s A m x E c →
      len _ ((p.spot i z a x u (.word A E)).defect (p.spot i z (!a) x u' (.word A E))) ≤ ε*c
  capacity {a x u u'} :
    p.lease a x u → p.lease (!a) x u' → ∀ z δ, p.allow a x u u' z δ → ∀ ε, 0 < ε →
    ∀ᶠ i in J.f, ∀ {A m E c}, Slot s A m x E c →
      (len _).sb (p.spot i z a x u (.word A E) ⊔ p.spot i z (!a) x u' (.word A E)) ≤
        c * δ + ε*c
