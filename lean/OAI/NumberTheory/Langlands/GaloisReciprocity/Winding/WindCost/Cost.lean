module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coeff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostBound
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Markers
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GoodWire

/-!
# The winding cost certificate

Encapsulates the full cost estimate of the form needed from Paper 8. Prime `p`, global
representation `M`; estimates for windings on fibers over `F`. No
hypotheses on `M` here in the statement of what the certificate is;
the proof will require geometricity and effectivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open Lab EN ArithmeticIntersections

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Winding cost estimate on all label fields, fibers over `F`. -/
structure WindCost (B : Base) [B.R.Coherent] (N : Markers B.R)
    (M : ZpMatRep p (AbsGal ℚ) ι) (F : GField) (c : ℝ) : Prop where
  pos : 0 < c
  bound (m : ℕ) (hm : 0 < m)
    {K : GField} {Q : EpochWire B.R K.G} {w : ℝ} (hQ : GoodWire B K Q w)
    {C : Set K.G} (hC : Coset F K C)
    (D E : ALab finiteKit) (r : K.G → Piece D.lab E.lab)
    (hD : ∀ x : D, p^m • x = 0)
    (hE : ∀ x : E, p^m • x = 0) (hc : 1 < Nat.card E)
    (hr : IsReading M m K C D E r)
    {L : ℝ} (I : FBand L) (hI : I.len ≤ 0.54)
    {a κ : ℝ} (ha : 0 < a) (hw : (Profile.colored I.lo I.hi C a).mass < w)
    (hκ : 0 < κ) :
    CostBound Q.bundle (N.bundle D.lab) Q.slot I C (fun β => N.mark (r β))
      a κ w (Q.bundle.rank / w) (Real.log (Nat.card D) / Real.log (Nat.card E)) c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
