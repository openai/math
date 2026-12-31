module
import OAI.NumberTheory.Langlands.SbFactor

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Front
public import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Realizing triangle slack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Db

variable [Db.Law] {A : Ac.{0}} [QLinear A] [Abel A] [Measured A]

lemma Back.rk {X Y : A} {V W} {r : Rep X V} {s : Rep Y W}
    {f : Mor X Y} {g : V ⟶ W} (b : Back r s f g) :
    (price A).rk base g = (len A).rk f := by
  have h := debt_back b
  unfold debt miss at h
  rw [rep_len s] at h
  exact sub_right_inj.mp h

omit [Db.Law] in
lemma slack_eq {A : Ac.{0}} [Abel A] (L : Length A ℝ) {X Y Z : A}
    (f : Mor X Y) (g : Mor Y Z) (h : L.rk f + L.rk g = L Y) :
    L X + L Z - L Y = L f.ker.obj + L g.range.quot := by
  unfold Length.rk Length.sb at h
  linarith only [h, L.add (Mor.short_factor f), L.add (Mor.range g).short]

/-- Triangle slack is represented by a pair of heart objects, uniformly in test. -/
lemma slack (B : Ac.{0}) [QLinear B] [Abel B] [Measured B]
    {X Y Z} (t : (Db A).triCat.ext X Y Z) :
    ∃ D E : A, (price A).r base X + (price A).r base Z - (price A).r base Y =
      len A D + len A E ∧
      ∀ (e : AF A B), e.Exact → ∀ {F}, Print e F →
      (price B).r base (F.obj X) + (price B).r base (F.obj Z) - (price B).r base (F.obj Y) =
        len B (e D) + len B (e E) := by
  obtain ⟨f,g,t⟩ := t
  obtain ⟨_,⟨u⟩⟩ := repres X
  obtain ⟨_,⟨v⟩⟩ := repres Y
  obtain ⟨_,⟨w⟩⟩ := repres Z
  obtain ⟨a,h⟩ := front u v f
  obtain ⟨b,k⟩ := front v w g
  refine ⟨a.ker.obj,b.range.quot,?_,?_⟩
  · rw [← rep_len u, ← rep_len v, ← rep_len w]
    apply slack_eq
    rw [← h.rk, ← k.rk, rep_len v]
    exact (price A).rk_add _ t
  · intro e he F p
    rw [← rep_len (p.rep u), ← rep_len (p.rep v), ← rep_len (p.rep w)]
    refine slack_eq ((len B).precomp he) a b ?_
    rw [Length.precomp_rk, Length.precomp_rk, ← (p.back h).rk, ← (p.back k).rk,
      (price B).rk_add _ (p.t.exact t)]
    exact (rep_len (p.rep v)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
