module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Watch

/-! # The zero level -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
variable {R : Roster} (S : Shape R) {l m : ℕ∞}

lemma atlas_zero (A : R.Alg) (x y : S.atlas 0 A) : x = y := by
  funext i; exact Subsingleton.elim _ _

lemma climb {A : R.Alg} (h : l ≤ m) (x : S.atlas l A) :
    ∃ y, (S.forget h).app y = x := by
  rcases eq_or_ne l 0 with rfl|hl
  · exact ⟨fun _ => (fun _ => 1,1),S.atlas_zero ..⟩
  exact ⟨_,forget_pad (pos_iff_ne_zero.mpr hl) h x⟩

lemma climbActor {A : R.Alg} (h : l ≤ m) {a : S.Actor l A} {q} (ha : a.Fits q) :
    ∃ b : S.Actor m A, b.Fits q ∧ Actor.lower h b = a := by
  rcases eq_or_ne l 0 with rfl|hl
  · refine ⟨1,Actor.fits_one q,?_⟩
    funext i; exact Subsingleton.elim _ _
  exact liftActor (pos_iff_ne_zero.mpr hl) h ha

lemma Watch.climb {S : Shape R} (w : Watch S) {K : Type} [Field K] [Algebra R.k K]
    [IsAlgClosed K] (x : S.atlas l (CommAlgCat.of R.k K)) :
    ∃ i : Inspector S _, (S.forget le_top).app i.x = x := by
  obtain ⟨z,rfl⟩ := S.climb le_top x
  obtain ⟨i,rfl⟩ := w _ z
  exact ⟨i,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
