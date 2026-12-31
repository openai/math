module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stage
public import OAI.NumberTheory.Langlands.Price.IntegralSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat
import OAI.NumberTheory.Langlands.Price.Display

/-! # Supplying label bounds from a box budget -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot Sweep

variable {X Y : RatSlot} {G : Grid} {b : Table}

/-- Obtain label estimates from displayed evaluations. -/
lemma LensLaw.of_display
    (i : X.Q.IsIntegral) (s : X.Q.OrthoSplit)
    (ex : ∀ n, TriCat.Exact (lens G X n))
    (box : Y.Boxes G.d b)
    {D : X.Act ⥤ Y.Act} {F : X.Coef ⥤ Y.Coef}
    (d : ∀ j, (X.P (G.gap j)).Display (Y.P (G.gap j)) D)
    (f : X.Q.Display Y.Q F)
    (ev : ∀ n V, Nonempty
      (F.obj ((lens G X n).obj V) ≅ (lens G Y n).obj (D.obj V))) :
    LensLaw G X where
  integral := i
  split := fun h l => s h l
  exact := ex
  mass n j := by
    obtain ⟨c,pos,u⟩ := box.eval_cost (G.gap j) (G.label n)
    refine ⟨c,pos,fun V => ?_⟩
    rw [← f.mass, Y.Q.mass_iso (ev n V).some, ← (d j).mass]
    exact u _
  low n {p V} h := by
    have le := G.left (Nat.zero_le n) (x := G.label n) (by linarith)
    have k := box.eval_low (G.label n) ((d 0).low_iff.mpr h)
    exact f.low_iff.mp (Y.Q.low_mono (Y.Q.low_iso k (ev n V).some.symm) (by linarith))

  ge {n j} nj {p V} h := by
    obtain _|j := j
    · omega
    have le : (G.label j : ℝ) ≤ G.label n := by
      have : n ≤ j := by omega
      rw [G.label_cast, G.label_cast]
      gcongr
    have r := G.right (n := j) (x := G.label n) (by linarith)
    have k := box.eval_ge (G.label n) ((d (j+1)).ge_iff.mpr h)
    intro a lt
    exact f.high_iff.mp (Y.Q.high_iso (k (by linarith)) (ev n V).some.symm)

lemma LensLaw.of_boxes
    (i : X.Q.IsIntegral) (s : X.Q.OrthoSplit) (box : X.Boxes G.d b) :
    LensLaw G X :=
  .of_display i s (fun _ => box.exact _) box (fun _ => .refl _) (.refl _) (fun _ _ => ⟨.refl _⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
