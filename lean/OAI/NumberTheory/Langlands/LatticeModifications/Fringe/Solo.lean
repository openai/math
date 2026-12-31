module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Wage
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Note
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-!
# Forgetting pay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG CategoryTheory GhostSystem.Lat
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {G : GD X} {H : GD Y} {s : GhostSystem p G n}
  [PerfectLocal p X] [PerfectLocal p G.arr]
  [PerfectLocal p Y] [PerfectLocal p H.arr]
  {L M N : s.Lat} {f : Y ⟶ X}

variable {d : ℕ}

lemma pay_tone (w : Stave s d) : EPic.forget _ (pay w) = ∑ i, (w.tone i).cls := by
  rw [pay,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fee, EQC.det_one]
  rfl

private lemma pay_match {t : GhostSystem p G n} (w : Stave s d) (v : Stave t d)
    (same : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), w.atPt x = v.atPt x)
    (mat : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A), s.mat a = t.mat a) :
    pay w = pay v := by
  obtain rfl : s = t := by
    cases s; cases t
    congr
    funext A _ a
    exact mat a
  congr 1
  apply Ribbon.ext
  funext i
  apply GhostSystem.Lat.ext
  intro A _ x
  exact congrArg (fun z => z.v i) (same x)

lemma ordinary {t : GhostSystem p H n} (w : Stave s d) (v : Stave t d)
    (same : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A), w.atPt (f.app y) = v.atPt y) :
    Pic.pull f (∑ i, (w.tone i).cls) = EPic.forget _ (pay v) := by
  have : PerfectLocal p (GD.discrete Y).arr := ‹PerfectLocal p Y›
  let a := G.fromDiscrete f
  let b := H.fromDiscrete (𝟙 Y)
  rw [← pay_tone, ← EPic.forget_pull a, ← Pic.pull_id (EPic.forget _ (pay v)),
    ← EPic.forget_pull b, pay_pull, pay_pull]
  congr 1
  apply pay_match
  · exact same
  · intro A _ z
    exact (s.mat_id (f.app z)).trans (t.mat_id z).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
