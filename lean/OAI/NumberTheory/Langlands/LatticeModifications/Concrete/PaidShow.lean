module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
# What the weight program measures

Expose the connection with full arithmetic receipts.
-/
namespace Concrete
open Wall Wall.WT Wall.Ordnance Lab _root_.Filter AG AG.Space
open scoped AG.Concrete LatticeModifications.Concrete

lemma gloss_nil (P : Desk) (s : P.Script) : P.scaleGloss [] s = s := by
  simp [Desk.scaleGloss,rune]

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]

set_option backward.isDefEq.respectTransparency.types false in
lemma wage_nil {b : A.ChartBook σ} {P : Scene (orthant σ)}
    (st : b.Stand P) (n : Seal.Mode) (D : ℕ) (Y) :
    (st.matinee n D Y).wage [] = (st.bounty n).stamp Y := by
  funext X s
  simp [ChartBook.Stand.matinee,ChartBook.scaleGloss,Direction.scaleGloss,gloss_nil]

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)] [ReelBase R]
    [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]

/-- On bare price objects: the WT program value
(using its smooth weight interface) is evaluation of the measurement
polynomial at zero. -/
theorem show_value (h : Launch R) {d : Dial S σ}
    (a : A.WTReady) (v : d.Valid)
    {P : Scene (orthant σ)} {st : (A.alcove d).Stand P}
    {n : Seal.Mode} {D : ℕ} (hc : st.Cinema n D)
    (i : R.I) (j : ℕ) (e) (Y) (z) :

    WTProgram.run A d i j e ((st.bounty n).stamp Y) z =
      MvPolynomial.eval 0 (feature (Canvas.smooth _) ((charged R).sign A d i j e)
        (st.matinee n D Y) z) := by
  have g := ((h.sound a).room d v i j e).feature_rune (Canvas.smooth _)
    (hc.matinee_valid Y) [] z
  rw [wage_nil,runeAt_nil] at g
  rw [g,chosenProgram_eq]
  rfl

end Concrete
end OAI.NumberTheory.Langlands.LatticeModifications
