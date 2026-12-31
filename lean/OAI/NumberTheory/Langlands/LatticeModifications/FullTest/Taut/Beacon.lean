module

import OAI.NumberTheory.Langlands.DG.Exact

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Share
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.ReserveSupply
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.TriCat.ThickOrth
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Equal-label comparison reflected in the bare economic tester
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Taut

open _root_.CategoryTheory Limits PIT Program Upper Trials DG Cube

private theorem cells [RoofLaw] {ι : Type} (S : Test ι) (X : S.Tw.Obj)
    (h : ∀ i n, Subsingleton (S.gen.obj (X.cell i) ⟶ S.T.triCat.shift (S.q.ob X) n)) :
    S.null X := by
  have t := tw.stable_of_terms ((TriCat.thick_orth_target
    (C := S.T.triCat) (S.q.ob X)).toStable.comap S.q.exact) X h 0
  change Subsingleton (S.q.ob X ⟶ S.T.triCat.shift (S.q.ob X) 0) at t
  rw [TriCat.shift_zero] at t
  exact S.null_iff.mpr ((IsZero.iff_id_eq_zero _).mpr (t.allEq ..))

variable {I : Type} {M : Machine I} {S : Stock M}

private lemma dom_equal {a : Crew M Idle} {flat}
    (w : a.Sound S.E flat) (s : Word S.E)
    {p : S.E.Packet} (d : S.E.head.lab s.tag = S.E.head.lab p.val.tag) :
    ∀ᶠ b in tests w s, Dom b.x.toContext p := by
  have e : s.tag.width = p.val.tag.width := by
    funext i
    by_cases j : i ∈ S.F
    · exact congrFun d ⟨i,j⟩
    rw [s.ok.approaches.supports _ j, (parcel p).approaches.supports _ j]
  filter_upwards [dom_self w s, has w s p] with b i j
  refine ⟨j,?_⟩
  change S.F.White (_ + p.val.tag.width)
  rw [← e]
  exact i.2

lemma reflect [RoofLaw] {a : Crew M Idle} {flat} (w : a.Sound S.E flat)
    {p q : S.E.Packet} (d : S.E.head.lab p.val.tag = S.E.head.lab q.val.tag)
    (f : p ⟶ q)
    (k : ∀ r, a r → ∀ x : Context M Idle, x.OK S.s → Dom x p → Dom x q →
      IsIso (look r x f)) :
    IsIso (S.E.program.test.gen.map f) := by
  have o := reserves w.basic
  obtain ⟨s,e⟩ := o.word (S.E.head.lab p.val.tag)
  have cert (n) : Cert w s (tot (beam f)) n := by
    filter_upwards [dom_equal w s e, dom_equal w s (e.trans d)] with b i j
    have g (v) : (page w b).dom ((beam f).obj v) := by
      rcases vbit v with rfl|rfl
      · exact i
      · exact j
    refine ⟨g,?_⟩
    erw [Test.Reading.apply_tot]
    exact acyclic _ (k _ b.valid _ b.x.ok i j) _
  refine S.E.program.test.unit_of_null_cube (beam f) (cells _ _ fun v n => ?_) rod
  refine vanish_at w o (Course.basics_full flat) (rising_full w o) _ s ?_
    (.refl _) (cert _)
  rcases vbit v with h|h
  · subst v; exact e
  · subst v; exact e.trans d

end Taut
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
