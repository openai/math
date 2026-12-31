module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints

import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Consensus of calibrated charge on sections through horizontal enlargement

A compatibility law for use on the `Cinema` credential. When there's
delivery to the larger palette through a bare venue arrow, the two
measurements agree through that arrow, on earlier width directions.
Here we only need the case where the units are identical.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Good

open AG AG.Space Ordnance _root_.CategoryTheory Lab Film

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E]
    [AG.Good (pt R.k)] [ChowPointAPI R.k] [ProperCancel (Space R.k)] [R.Valid]
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {σ τ : Type} [Finite σ] [Finite τ]
    {d : Dial S σ} {D : Dial S τ} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {Q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant τ)} {m n : Seal.Mode} {a b : ℕ}
    {s : (A.alcove d).Stand P} {t : (A.alcove D).Stand Q}
    {p : Almanac R}

theorem consensus (good : p.Good A)
    (vd : d.Valid) (vD : D.Valid) (inc : d.Includes D f)
    (hs : s.Cinema m a) (ht : t.Cinema n b) {F : (P.sec m).C ⟶ (Q.sec n).C}
    (h : (s.bounty m).Delivers Eq f (t.bounty n) F 1)
    (i j e) (C : Canvas A.D) (z) {X Y} (iso : F.obj X ≅ Y) :
    watch (.ofRat f) (feature C (p.sign A D i j e) (t.matinee n b Y) z) =
      feature C (p.sign A d i j e) (s.matinee m a X) z := by
  have lo := good.room d vd i j e
  have hi := good.room D vD i j e
  rw [← IsCharge.iso (hi.feature_charge C ht z) iso]
  have lift := h.fromBelow (by norm_num) X
  rw [Complex.ofReal_one] at lift
  apply rune_ext
  intro l
  rw [runeAt_watch, map_zero,
    hi.feature_rune C (ht.matinee_valid _), lo.feature_rune C (hs.matinee_valid _)]
  rw [good.enlarge d vd i j e C D vD f inc 1
    ((hs.matinee_valid X).trusted l) ((ht.matinee_valid _).trusted _) (lift.scaleGloss l), one_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Good
