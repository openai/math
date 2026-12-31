module

public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Box condition does not separately test vertex 0 for nonempty words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Tags

lemma link_iff_nonzero {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
    {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
    {π : E ≃ E} {t t' : P.Panel → Tag p K} (hw : 0 < P.word.length)
    {d : P.BoxIdx → ℝ} (hd : Profile.Native (p : ℝ) d)
    (x : (ofTag P π t).String) (y : (ofTag P π t').String) :
    String.LinkBox d x y ↔
      (∀ i : P.Vertex, i ≠ 0 → Coset.Close (depth p K (d (.inl i))) (x.lat i) (y.lat i)) ∧
      ∀ j : P.Aux, Coset.Close (depth p K (d (.inr j))) (x.aux j) (y.aux j) := by
  refine ⟨fun h => ⟨fun i _ => h.lat i, h.aux⟩, fun h => ⟨?_, h.2⟩⟩
  intro i
  by_cases hi : i = 0
  · subst i
    rw [x.start,y.start]
    refine Coset.Close.mono ?_ (depth_antitone hd.cut)
    let q := ofTag P π t
    exact (h.1 (Fin.last _) (Fin.ne_of_val_ne hw.ne')).shiftMap q.perm q.frobA q.frob
      q.frob_algebraMap (fun _ h => frob_mem_depth.mpr h)
  · exact h.1 i hi

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
