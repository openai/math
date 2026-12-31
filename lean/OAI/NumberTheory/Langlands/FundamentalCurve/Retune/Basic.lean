module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EllPointBasic

/-! Comparison of elliptic points over a field relabel. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

abbrev send (e : Retag k l) (R : CommAlgCat.{0} k) := e.al R

abbrev push (e : Retag k l) {R S : CommAlgCat.{0} k} (f : R ⟶ S) : send e R ⟶ send e S :=
  e.via f

def sign {A : Type*} [Neg A] : Bool → A → A
  | false, x => x
  | true, x => -x

variable [Points k] [Points l]

/-- Point comparison up to choice of bill atoms. Orientation shared
if `neg` is false, reversed otherwise. -/
structure Tune (e : Retag k l) (neg : Bool) where
  pi (R) : Phi R ≃ₗ[ℚ] Phi (e.al R)
  i {R} (x) : pi R (Phi.i x) = sign neg (Phi.i (pi R x))
  lcq {R : CommAlgCat.{0} k} (z : LCQ R) (x) : pi R (z • x) = (show LCQ (e.al R) from z) • pi R x
  map {R S} (f : R ⟶ S) x : pi S (Phi.map f x) = Phi.map (e.via f) (pi R x)
  atoms {n} (a : BillAtom k n) : ∃ b : BillAtom l n,
    ∀ {R S} (f : R ⟶ S) {x u}, a.Coord f x u ↔ b.Coord (e.via f) (pi R x) u
  atoms' {n} (b : BillAtom l n) : ∃ a : BillAtom k n,
    ∀ {R S} (f : R ⟶ S) {x u}, a.Coord f x u ↔ b.Coord (e.via f) (pi R x) u
  theta {R S} (f : R ⟶ S) {x u} :
    (BillAtom.theta k).Coord f x u ↔ (BillAtom.theta l).Coord (e.via f) (pi R x) u

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
