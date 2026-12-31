module

public import OAI.NumberTheory.Langlands.Hasse
public import OAI.NumberTheory.Langlands.AG.Cup.Port
public import OAI.NumberTheory.Langlands.AG.API

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper
open AG Space GD Pixel _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k} {G : GD X}
  {s : G.Pixel} {d : ℕ} {H : Hasse s d} {n : ℤ}

private lemma enter (h : H.Proper n) (x : X.Pt) (hx : x ∈ s.set) :
    ∃ i : Fin (d+1), x ∈ (H.step i).set ∧ x ∉ (H.step (i.val+1)).set := by
  by_contra! c
  have all (i : ℕ) (hi : i ≤ d+1) : x ∈ (H.step i).set := by
    induction i with
    | zero => rwa [h.start]
    | succ i ih => exact c ⟨i,hi⟩ (ih (by omega))
  simpa [h.last] using all _ le_rfl

public lemma line_port [ChartedAPI k] (h : H.Proper n) : H.line ∈ Cup.port _ := by
  apply Cup.mem_port_of_stroke
  intro Y J f F hy y dense
  obtain ⟨i,hx,hn⟩ := h.enter (ptMap (f ≫ s.inc) y) (by rw [ptMap_comp]; exact s.mem _)
  have all (p : Y.Pt) : p ∈ ptMap (f ≫ s.inc) ⁻¹' (H.step i).set := by
    apply closure_minimal _ ((H.step i).closed.preimage (continuous_ptMap (f ≫ s.inc))) (dense p)
    exact Set.singleton_subset_iff.mpr hx
  have r := ChartedAPI.Charted_reduced hy
  let F' := (H.step i).liftMap r (F.trans s.map) all
  refine ⟨(H.cut i).pull F', H.q⁻¹, ?_, inv_ne_zero h.pos.ne', ?_⟩
  · rw [Cup.Stroke.zeros_pull]
    change ptMap ((H.step i).lift r all) y ∉ (H.sec i).zeroSet
    rw [← h.zero, Set.mem_preimage, ← ptMap_comp]
    exact hn
  · have e := linePull_trans F' (down (H.sub i)) H.line
    rw [← H.cut_line i, map_smul] at e
    let V : Map J s.gd f := F'.trans (down (H.sub i))
    have vv : F = V := by
      suffices ∀ (U W : Map J s.gd f), U.arr = W.arr → U = W by
        apply this
        ext A b : 2
        exact Restrict.Arrow.ext (F.src b) (F.tgt b) rfl
      rintro ⟨⟩ ⟨⟩ rfl
      rfl
    rw [Cup.Stroke.cl_pull, (congrArg (fun u => linePull u H.line) vv).trans e,
      inv_smul_smul₀ h.pos.ne',sub_self]
    exact Submodule.zero_mem _

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper
