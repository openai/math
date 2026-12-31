module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Cold
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Stopping a fork
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

namespace Frost

variable {c : Frost R} {X X' Y Z Y' Z' : R.C}
    {f : Mor X Y} {g : Mor X Z}

lemma Stops.pair {i : Mor X X'} {j : Mor Y Y'} {k : Mor Z Z'} {f' : Mor X' Y'} {g' : Mor X' Z'}
    (h : c.Stops (bip.lift f g))
    (p : Patch i j f f') (q : Patch i k g g')
    (u : j.Epic) (v : k.Epic) : c.Stops (bip.lift f' g') :=
  h.go (i := i) (by
    apply bip.ext_in
    · simpa [Patch] using p
    · simpa [Patch] using q) (bip.epic_map u v)

/-- Censor at a fork. -/
lemma stops_fork (a : f.Epic) (b : g.Epic)
    (h : c.mem (f.ker ⊔ g.ker).quot) : c.Stops (bip.lift f g) := by
  let p := (bip.lift f g).range.proj
  let l := f ≫ₐ bip.inl ≫ₐ p
  let r := g ≫ₐ bip.inr ≫ₐ p
  have z : l + r = 0 := by
    have := (bip.lift f g).exact_range.seq_eq_zero
    rwa [bip.lift,Mor.add_seq,Mor.seq_assoc,Mor.seq_assoc] at this
  have t : f.ker ⊔ g.ker ≤ l.ker := by
    refine sup_le ?_ ?_
    · exact Mor.ker_le_seq ..
    · rw [eq_neg_of_add_eq_zero_left z,Mor.ker_neg]
      exact Mor.ker_le_seq ..
  have m : l.Epic := by
    apply l.exact_range.epic_iff.mpr
    have u := l.exact_range.seq_eq_zero
    apply (bip.lift f g).range.proj_epic.cancel.mp
    rw [Mor.seq_zero]
    apply bip.ext_out
    · apply a.cancel.mp
      simpa [l,p] using u
    · have y : r ≫ₐ l.range.proj = 0 := by
        rw [eq_neg_of_add_eq_zero_right z,Mor.neg_seq,u,neg_zero]
      apply b.cancel.mp
      simpa [r,p] using y
  rw [← (f.ker ⊔ g.ker).short.exact.seq_desc (Sb.proj_epic _) _ (Mor.le_ker_iff.mp t)] at m
  exact c.epi (.of_seq m) h
lemma pull_fork {S : Arith} (m : R.Map S) {c : Frost S}
    (h : c.Stops (bip.lift (m.c.map f) (m.c.map g))) :
    (c.pull m).Stops (bip.lift f g) := by
  rw [← m.c.bipIso_lift] at h
  apply (c.stops_pull m _).mpr
  exact h.go (i := aid _) (by simp [Patch]) (m.c.bipIso Y Z).inv_isIso.epic

lemma tensor_fork (pad : ∀ {X}, c.mem X → ∀ A : R.Bundle, c.mem (A.obj ⊗ₒ X))
    (h : c.Stops (bip.lift f g)) (A : R.Bundle) :
    c.Stops (bip.lift (A.obj ◁ₐ f) (A.obj ◁ₐ g)) :=
  (h.tensor pad A).go (i := aid _) (by
    unfold Patch; rw [Mor.aid_seq]
    exact (tLeft _).bipIso_lift f g) ((tLeft A.obj).bipIso _ _).hom_isIso.epic

end Frost

variable [R.TraceKit] {v : Place R} (e : v.Eval) {A B C : R.Bundle}
    {f : Mor A.obj B.obj} {g : Mor A.obj C.obj}
/-- If overlap stabilizes at t, then evaluation fork stops at t. -/
lemma censor {s : Specialization v} (hs : s.Rat) {t : ℝ} {p q : A.Cut}
    (a : f.Epic) (b : g.Epic) (hp : (A.map B f).ker = p) (hq : (A.map C g).ker = q)
    (h : (⨆ u ≥ 0, ENNReal.ofReal (e.overlap s u A p q))
      ≤ ENNReal.ofReal (e.overlap s t A p q)) :
    (cold e t).Stops (bip.lift f g) := by
  apply Frost.stops_fork a b
  have w : OverlapRecord A p q (f.ker ⊔ g.ker).quot := by
    rw [← hp,← hq]
    refine ⟨A.rational_ker ..,A.rational_ker ..,?_⟩
    rw [Bundle.sat_ker,Bundle.sat_ker]
    exact ⟨.refl _⟩
  change e.Done _ _
  simp only [Place.Eval.Done,e.loss_nonneg_iSup,w.trace e hs]
  exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
