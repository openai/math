module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Aperture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Canopy

/-! API: Aerial camera on an isotope. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {L : Type} [AddCommGroup L] {C : Ac.{0}} [Abel C] [Space C] {X : C}
variable [Phases]

def DeckWord (d : ℤ) (u : P) (f : P → El X) :=
  ∀ x {l}, Period l → f (x+l) = multiplier d u l x • f x

/-- S recovers base ribbon R along n. -/
def Ribbon.Rollback (S R : Ribbon X) (n : ℤ) :=
  ∀ {d u f}, f ∈ R.tape d u ↔
    (fun x => f (n*x)) ∈ S.tape (n^2*d) (n*u) ∧ DeckWord d u f

def Mosaic.Isotope (a : Mosaic L X) := ∀ i x, (a.tile i).q x = 0

variable [Measured C] [LengthComplete C] [Division] [TorsionData]

/-- Cameras meeting aerial specifications. -/
structure Aerial (R : L → Ribbon X) : Prop where
  air (x) : (R x).OpenSky
  semi (x) (A) : (R x).deg A ≤ 0
  scalar {d u} {f : P → K0} (hf : f ∈ code d u) (y : El X) :
    (fun s => f s • y) ∈ (R 0).tape d u
  neg {x d u f} (hf : f ∈ (R x).tape d u) :
    (fun s => f (-s)) ∈ (R (-x)).tape d (-u)
  sky (x : Axes L) {D} (hd : Badge.Sunny D) (u) :
    ∃ T : Tape Plane X, D.det * len C X ≤ T.mass ∧
      ∀ f ∈ T, ∀ p z, (fun s => f (along p z s)) ∈
        (R (run x p)).tape (deg D p) (twist D u p z)

/-- Descent along any slope denominator clearing. -/
class AerialLaw [UnaryLaws] : Prop where
  descend {L : Type} [AddCommGroup L] {C : Ac.{0}} [Abel C] [Space C] [Measured C]
    [LengthComplete C] {X : C}
    {a : Mosaic L X} (h : a.Isotope) (n : ℤ) [NeZero n] :
      ∃ R : L → Ribbon X, (∀ x, (a.ribbon x).Rollback (R x) n) ∧ Aerial R

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
