module

public import OAI.NumberTheory.Langlands.LevelHeight

/-!
# Horizontal vector photos
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open ED ArithmeticIntersections
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level)

/-- Horizontal scalar, uncompleted. -/
abbrev hScalar : Scalar L.H := L.D.sub.scalar B.heightScalar false

variable [Division]

/-- Pull action on height (right action with multiplier √scale). -/
def hPull (z : L.Z) (v : L.height) : L.height :=
  (Real.sqrt z.scale : ℂ) • L.heightRep.ρ z⁻¹ v

variable {d : Type} [Fintype d]

/-- Realized diagram in ambient arithmetic. -/
abbrev realDiagram (D : Diagram d L.H.B) :=
  D.post (L.horiz false).realize.bundleAF

/-- A vector at this level, represented by an actual horizontal diagram,
compatibly with translates. -/
structure Photo (D : Diagram d L.H.B) (x : d → ℂ) (v : L.height) : Prop where
  horizontal : L.hScalar.Horizontal D
  vec : B.heightScalar.vec (L.realDiagram D) x = v
  tr (z : L.Z) :
    B.heightScalar.vec
      (L.realDiagram (D.post (L.D.translate false z).bundleAF)) x = L.hPull z v

/-- Inputs from horizontal vector theory. -/
class Outlook : Prop where
  valid : L.hScalar.Valid
  ambient_valid : B.heightScalar.Valid
  rank_tr (z : L.Z) (X : L.H.G) :
    L.H.rank ((L.D.translate false z).g X) = L.H.rank X
  tr {d : Type} [Fintype d] {D} (h : L.hScalar.Horizontal (d := d) D) (z : L.Z) :
    L.hScalar.Horizontal (D.post (L.D.translate false z).bundleAF)
  realize {d : Type} [Fintype d] {D} (h : L.hScalar.Horizontal (d := d) D) :
    B.heightScalar.Horizontal (L.realDiagram D)
  gram_realize {d : Type} [Fintype d] {D} (h : L.hScalar.Horizontal (d := d) D) (x y) :
    gram (L.realDiagram D) x y = gram D x y
  spect {d : Type} [Fintype d] {D x v} (h : L.Photo (d := d) D x v)
      {Z : L.H.B} (hz : 0 < brank Z) : L.Photo (D.post (tRight Z)) x v
  gram_spect {d : Type} [Fintype d] {D} (h : L.hScalar.Horizontal (d := d) D)
      {Z : L.H.B} (hz : 0 < brank Z) (x y) :
    gram (D.post (tRight Z)) x y = gram D x y
  efficient (v : L.height) {ε : ℝ} (he : 0 < ε) :
    ∃ (d : Type) (_ : Fintype d) (D : Diagram d L.H.B)
      (a : d → GaussRat) (w : L.height),
      let x := GaussRat.toComplex ∘ a
      L.Photo D x w ∧ dist v w < ε ∧
      (gram D x x).re + ‖v‖ ^ 2 - 2 * (⟪v,w⟫_ℂ).re < ε

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
