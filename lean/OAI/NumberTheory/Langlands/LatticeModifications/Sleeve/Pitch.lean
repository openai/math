module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.YawPair
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Plan.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Belt.RibbonBelt
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Capsule
public import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Data at a booster mask
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

open Peak Rees Wall

/-- One pitch, at fixed row and mask.
The station s occurs only through F; we will need it compatible
with the arena station for slots. -/
structure Pitch (p : Plan s v Z) (i : ℕ) (z : Z) where
  r : Roster
  S : Wall.Shape r
  x : Pod S M
  y : Pod S M
  arena : Arena S M
  H : Heart
  duo : Duo x y arena
  P : High arena
  B : Bourse x y H Z
  h : ℚ
  L : YawPair x y
  d : Bool → ℚ
  F : AF (bowl s.U v.lamp).C H.C
  earn : Bool → Qty → ℚ → ℝ

namespace Pitch
variable {p : Plan s v Z} {i : ℕ} {z : Z} (D : Pitch p i z)

abbrev Log := Bracket D.x D.y
abbrev Open (l : D.Log) := l.Open D.duo D.h
abbrev Earns := D.B.Earns D.duo D.P D.h

@[instance_reducible]
def stage (l : D.Log) : Tag D.H.C Z :=
  ⟨D.B.base.obj l,(D.B.delta D.h).obj l,fun k => D.B.beta D.h k l⟩

@[instance_reducible]
def trade (l k : D.Log) (f : Lots l k) : Move (D.stage l) (D.stage k) :=
  ⟨D.B.base.map f,(D.B.delta D.h).map f⟩

abbrev groundLog (w : Qty) (A : Batch M.N) : D.Log :=
  (ground D.x D.y w).bracket A

abbrev Token (w A) := Pin (D.stage (D.groundLog w A)) ((p.tag i z w A).post D.F)

/-- Accepted tokens for neutral comparisons. -/
abbrev Stamp := ∀ w A, D.Token w A → Prop

/-- Standing laws. -/
structure Works (ok : D.Stamp) : Prop where
  scale : D.F.Scales 1
  sat : D.F.SaturatedEmbedding
  disjoint : Disjoint D.x.F D.y.F
  wide : 0 < D.h
  joint {l} : D.Open l → (D.stage l).Joint
  paid {l k f} : D.Open l → D.Open k → D.Earns l k f → (D.trade l k f).Paid
  switch {A B} (l k l' k' : Seat D.x D.y) (e : Tape M A B) :
    let a := l.bracket A
    let b := k.bracket B
    let c := l'.bracket A
    let w := k'.bracket B
    let u := Tape.id M A
    let t := Tape.id M B
    D.Open a → D.Open b → D.Open c → D.Open w →
    D.B.pays a b e → D.B.pays b w t → D.B.pays a c u → D.B.pays c w e →
      (D.trade a b e).v ≫ₐ (D.trade b w t).v = (D.trade a c u).v ≫ₐ (D.trade c w e).v
  pinned {w A t} : ok w A t → t.hom.Paid
  neutral {w A t w' A' t'} : ok w A t → ok w' A' t' → ∀ e : Tape M A A',
    let a := D.groundLog w A
    let b := D.groundLog w' A'
    let g := D.trade a b e
    D.B.pays a b e ∧ g.Paid ∧
    g.v ≫ₐ t'.v.hom = t.v.hom ≫ₐ D.F.map (mealMap s.U v.lamp e)

abbrev path := D.L.seat
abbrev node (a : Bool) (w : Qty) (u : ℚ) (A : Batch M.N) : D.Log :=
  (D.path a w u).bracket A

@[instance_reducible]
def belt (a : Bool) (w : Qty) (u : ℚ) (A : Batch M.N) (c : ℝ) (t : D.Token w A) :
    Belt ((p.tag i z w A).post D.F) where
  rail r := D.stage (D.node a w r A)
  down _ _ := D.trade _ _ (Tape.id M A)
  pin := t
  r x := D.earn a w x * c
  z := u
  d := D.d a

abbrev flag (a w u A) := (p.cut i z a w u A).post D.F

abbrev Cropped (a w u A c) := Rod D.B D.duo D.P D.h (D.d a) u (D.path a w) A
  (fun x => D.earn a w x * c)

/-- License at one sticker. -/
structure Worn (ok : D.Stamp) (a : Bool) (w : Qty) (u : ℚ) (A : Batch M.N) (c q : ℝ) :
    Prop where
  cropped : D.Cropped a w u A c
  token : ∃ t, ok w A t
  clamp {t} : ok w A t → (D.belt a w u A c t).Clamped (len _) (D.flag a w u A) q

/-- Admission at one pose, with tolerance ε. -/
structure Admits (ok : D.Stamp) (a : Bool) (w : Qty) (u : ℚ) (ε : ℝ) : Prop where
  balanced : Balanced D.x D.y w
  fits {x} : Room (D.d a) u x → (D.path a w x).Fits D.duo D.h
  quiet : Quiet (D.d a) u (D.earn a w) ε
  agrees : |D.earn a w u - p.xi a w u z| ≤ ε
  worn {A m E c} : Slot s A m w E c →
    0 ≤ c ∧ D.Worn ok a w u (.word A E) c (ε*c)

/-- Vertical delta image. -/
def streak (a : Bool) (w : Qty) (x : ℚ) (A : Batch M.N) :
    Sb (D.stage (D.groundLog w A)).x :=
  (D.trade (D.node a w x A) (D.groundLog w A) (Tape.id M A)).x.range

/-- A crossing, from an active yaw on a left/right arm to a yaw on the other. -/
def Crosses (a : Bool) (w : Qty) (u u' : ℚ) :=
  ∀ {A m E c}, Slot s A m w E c →
    D.streak a w (u+2*D.d a) (.word A E) ≤ D.streak (!a) w (u'+D.d (!a)) (.word A E)

/-- Pitch coupon. -/
abbrev Pass {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
    (a : Bool) (w : Qty) (u : ℚ) :=
  Coupon (Ym := Y) (G := E) D.B D.duo D.P (D.L.tick a w u)
