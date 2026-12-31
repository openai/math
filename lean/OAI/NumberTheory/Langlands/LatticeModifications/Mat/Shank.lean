module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shank
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide.Valid.Diagonal

/-!
# Firing matrices carrying period pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open PIT Bench.Eye

namespace Mat.Shank

variable {I : Type} {M : Machine I} {i : I} {p : Pkt (M.N i) Grade}
variable {f g : Mat (M.R i) (M.bench i).A p p} {a b : ∀ j, (M.bench i).Arr (p.term j).aux (p.term j).aux}

lemma into (h : f.Shank a) (j : p.idx) :
    (M.bench i).F.map (M.into i p j) ≫ₐ M.fire i f =
      (M.bench i).A.wr (a j) ((M.R i).v (p.term j).g) ≫ₐ (M.bench i).F.map (M.into i p j) := by
  rw [M.into_fire, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [h.diag, Ent.ofEq, Ent.eval, Car.act_regrade, Car.act_pure]
  · intro k _ n
    simp [h.off j k n.symm]

lemma off_wire (h : f.Shank a) (j : p.idx) :
    M.fire i f ≫ₐ (M.bench i).F.map (M.off i p j) =
      (M.bench i).F.map (M.off i p j) ≫ₐ (M.bench i).A.wr (a j) ((M.R i).v (p.term j).g) := by
  rw [M.fire_off, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [h.diag, Ent.ofEq, Ent.eval, Car.act_regrade, Car.act_pure]
  · intro k _ n
    simp [h.off k j n]

lemma fits {H K : Heart} {u : (M.bench i).Eye H} {v : (M.bench i).Eye K} {s : Slide u v}
    {r} (h : s.Valid r)
    (hf : f.Shank a) (hg : g.Shank b) (c : ∀ j, s.Fits (a j) (b j)) :
    s.Fits (M.fire i f) (M.fire i g) := by
  refine h.diagonal (fun j => (M.bench i).F.map (M.off i p j)) (fun j => (M.bench i).F.map (M.into i p j))
    ?_ (fun j => h.wr (c j) _) hf.into hf.off_wire hg.into hg.off_wire
  simpa using congrArg (M.bench i).F.map (M.wire_total i p)

end Mat.Shank

end OAI.NumberTheory.Langlands.LatticeModifications
