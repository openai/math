module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Pose.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Sundial

/-!
# Meridian stencil for polynomial charts

A generalization of the stencil over a mosaic. Tube centers are
restricted by proper incidence conditions, but tube *surroundings*
still include the entire bare neighborhood; likewise the flicker
germ hypothesis is over the ambient bare return locus.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

set_option autoImplicit false

open Profile

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)


abbrev Masks (A : Type) [CommRing A] := c.profile.Pose c.a A
abbrev Charts (A : Type) [CommRing A] := c.profile.Chart c.a A
abbrev Roles (A : Type) [CommRing A] := c.profile.Cast c.a A

def enact (l : c.a.Levels) (p : c.Masks F.W) : C.Strings :=
  c.unary (f := fun i => (C.tags i).String)
    (Pose.play l (C.tags c.i) t.z (fun _ => z_tag C t _ _ (h _)) p).string

variable {A : Type} [CommRing A] (s : c.Charts A)
  (f : A →+* F.W) (g : c.Masks F.W)

def face (x : s.I → F.W) : C.Strings :=
  c.enact C t h s.levels (g * s.pose f x)

def showplace (d : ℝ) : Set C.Strings :=
  {x | ∃ y, C.Near (.const d) x (c.face C t h s f g y)}

-- `Flicker` from Shape.Center.Sundial, Bare paradigms!

def Meridian : Prop :=
  (2 < R.p) → (∃ q hq, t = Tag.standard R.p q hq ∧ q ≠ 0) →
  s.Proper → ∀ (B : ℝ) {ε : ℝ}, 0 < ε →
  ∃ V : Set (s.I → ℤ), V.Finite ∧ ∃ H > 0, ∀ D ≥ H,
    ∀ (f : A →+* F.W) (g : c.Masks F.W),
    ∀ {κ}, κ ≤ B → ∀ {u}, c.Flicker C t h κ u → ∀ {y : ℝ}, y ≤ B →
    (∀ v ∈ V, ∀ x ∈ C.ball (c.face C t h s f g (fun i => v i)) D, (y+ε)*D ≤ u x) →
    ∀ d ∈ Set.Ioc 0 D, ∀ x ∈ c.showplace C t h s f g d, y*d ≤ u x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

structure JasperAPI : Prop where
  meridian {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
    {A : Type} [CommRing A] (s : c.Charts A) :
    c.Meridian C t h s
