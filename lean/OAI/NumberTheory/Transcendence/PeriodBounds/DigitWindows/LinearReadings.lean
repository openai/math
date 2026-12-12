module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance

/-!
# Linear readings

especially WireProof, LusterProof.
For economy, moved a helper lemma here for reuse in LusterProof.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
open CuspComparison OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

-- Subgroup reading hedge: adapt Current.LusterProof (`up`, `readProduct`)
-- to a more general shear allowing both the id self-test and upper test.
-- Also Compare *p-adic Schanuel* Exam Mission (probe_ray); OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Spectral
-- (switchable_read) and CuspComparison.Coarse and StateSpace.Mesh.Examples.
public lemma shear_reread [Digit] {A : Arena} {l u : ℝ} (h : l ≤ u)
    {X Y Q Z : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Q]
    (q : X → Q) (add : ∀ x y, q (x+y) = q x + q y)
    (r : Y → Z) (f : Y → X) (fiber : Refines r (q ∘ f)) :
    run (shear f) (reread A l u r ⊠ reread A l u q) =
      reread A l u r ⊠ reread A l u q := by
  rw [reread_pack h, run_reread h]
  apply reread_congr h
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    obtain ⟨er,eq⟩ : r a = r b ∧ q (x + f a) = q (y + f b) :=
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    rw [add, add, show q (f a) = q (f b) from fiber er, add_left_inj] at eq
    exact Prod.ext er eq
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    obtain ⟨er,eq⟩ : r a = r b ∧ q x = q y :=
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    exact Prod.ext er (((add x (f a)).trans
      (congrArg₂ (· + ·) eq (show q (f a) = q (f b) from fiber er))).trans (add ..).symm)

public lemma upper_reading [Digit] {A : Arena} {l u : ℝ} (h : l ≤ u)
    {X Q : Type} [Alphabet X] [AddCommGroup X] [AddCommGroup Q]
    (q : X → Q) (add : ∀ x y, q (x+y) = q x + q y) :
    Upper u (reread A l u q) := by
  intro Y _ f
  rw [← reread_id h]
  exact shear_reread h q add id f .id

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
