module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PaidShow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Income

/-!
# Show value for the full charge theorem
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open Wall Wall.WT Wall.Ordnance Lab AG AG.Space
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)] [ReelBase R]
    [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]

theorem show_value_wide (h : Launch R) {d : Dial S σ}
    (a : A.WTReady) (v : d.Valid)
    {P : Scene (orthant σ)} {st : (A.alcove d).Stand P}
    {n : Seal.Mode} {D : ℕ} (hc : st.Cinema n D)
    (i : R.I) (j : ℕ) (e) (C : Canvas A.D) (Y) (z) :
    WTProgram.wide A d i j e C ((st.bounty n).stamp Y) z =
      MvPolynomial.eval 0 (feature C ((charged R).sign A d i j e)
        (st.matinee n D Y) z) := by
  have g := ((h.sound a).room d v i j e).feature_rune C (hc.matinee_valid Y) [] z
  rw [runeAt_nil] at g
  rw [g, ← wage_nil st n D, chosenProgram_eq]
  exact LinearMap.congr_fun
    ((h.sound a).wide_eq_strike i j e v ((hc.matinee_valid Y).trusted []) C) z

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
