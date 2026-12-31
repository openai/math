module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Square
import OAI.NumberTheory.Langlands.CuffHeart
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Widening squares with sparse chart tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open CategoryTheory DG TriCat Widen Graph

variable {ι : Type} {L : Lab ι} {G : Graph} (S T : Bedplate L G)
    {D : DGCat.{0}} [Stable D] {r : ℝ}

/-- Tests simultaneously tiny on the wide pair. -/
def PairCharts (r : ℝ) (f : T.C ⟶ D) (g : S.C ⟶ D) : Prop :=
  ∀ i j, ∃ z ∈ L.tube, ∃ (p : Price D.triCat) (s a : ℝ),
    f.Shows (T.price z) p s ∧ g.Shows (S.price z) p (r * s) ∧
      (T.price z).Ioc a (a + 1) (T.gen.obj i) ∧
      (T.price z).Ioc a (a + 1) (T.gen.obj j)

namespace PairCharts

variable {S T} {f : T.C ⟶ D} {g : S.C ⟶ D} {θ : S.C ⟶ T.C}
    (m : S.PairCharts T r f g)

include m

lemma narrow : T.Narrow := by
  intro i j
  obtain ⟨_, hz, _, _, _, _, _, hi, hj⟩ := m i j
  exact ⟨_, hz, _, hi, hj⟩

lemma match_rep (h : S.Widening T r θ) {q : T.gen ⟶ S.gen.post θ.h} (k : Pinned q)
    {q' : T.gen.post f.h ⟶ S.gen.post g.h} (k' : Banding q') :
    ∃ i : (S.gen.post θ.h).post f.h ≅ S.gen.post g.h,
      (Rep.postF f.h).map q ≫ i.hom = q' := by
  apply h.match_of_jointly k k'
  intro i j
  obtain ⟨_, hz, p, s, a, hf, hg, hi, hj⟩ := m i j
  refine ⟨p, a, ⟨hf.high hi.1, hf.low hi.2⟩, ⟨hf.high hj.1, hf.low hj.2⟩, fun v => ?_⟩
  rw [hg.charge, hf.charge, (h.shows hz).charge, Complex.ofReal_mul,
    mul_comm (r : ℂ) s, mul_assoc]

lemma cuffs (h : S.Widening T r θ) {q : T.gen ⟶ S.gen.post θ.h} (k : Pinned q)
    {q' : T.gen.post f.h ⟶ S.gen.post g.h} (k' : Banding q')
    {i} {e d : G.edge i i}
    (w : CuffPair (C := D.triCat) ((T.gen.post f.h).map e) (q'.app i)
      ((T.gen.post f.h).map d)) :
    CuffPair (C := T.C.triCat) (T.gen.map e) (q.app i) (T.gen.map d) := by
  obtain ⟨u, rfl⟩ := m.match_rep h k k'
  obtain ⟨_, _, _, _, _, hf, _, hi, _⟩ := m i i
  apply hf.display'.reflect_cuffPair hi
  let j := Rep.isoAt u i
  apply w.of_iso (.refl _) j.symm
  · simp
  · change (f.h.map (q.app i) ≫ j.hom) ≫ j.inv = _
    simp
  · simp

end PairCharts

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
