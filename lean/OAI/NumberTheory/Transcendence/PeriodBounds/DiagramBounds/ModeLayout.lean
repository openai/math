module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSeeds
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Label/mode layout

Gate manipulations for ArithmeticPlans layout in the Safe world.
Uses D HatchTrace; weave coherence as in MetricCompletion (and D Control,
and the earlier Schanuel proofs).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticPlans
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation
open scoped Alphabet

variable {ι : Type} {m : ValuedScale ι} (K : ArithmeticPlans ι)
  {S : Safe m → Type*} [Wires S]
  [Digit] {X Y : Type} [Alphabet X] [Alphabet Y] {p q : Pile}

lemma send_pack (e : X ≃ Y)
    (x : S ((K.row X).safe m)) (a : S ((K.modes p).safe m)) :
    run (AdmissibleGate.perm (K.send p e)) (x ⊠ a) =
      run (AdmissibleGate.perm (rowMap K.l e)) x ⊠ a := by
  let g : (K.row X).safe m ⇝ (K.row Y).safe m := AdmissibleGate.perm (rowMap K.l e)
  have eq :
      (g ⨷ (idG : (K.modes p).safe m ⇝ _)) = AdmissibleGate.perm (K.send p e) := by
    dsimp [g]
    hatch!
    intros
    rfl
  rw [← eq, run_par, run_id]
  rfl

lemma join_pack
    (x : S ((K.row X).safe m)) (a : S ((K.modes p).safe m))
    (y : S ((K.row Y).safe m)) (b : S ((K.modes q).safe m)) :
    run (AdmissibleGate.perm (K.join X Y p q)) ((x ⊠ a) ⊠ (y ⊠ b)) =
      run (AdmissibleGate.perm (rowZip K.l X Y)) (x ⊠ y) ⊠ (a ⊠ b) := by
  let g : (K.row X).safe m ◇ (K.row Y).safe m ⇝ (K.row (X × Y)).safe m :=
    AdmissibleGate.perm (rowZip K.l X Y)
  let A := (K.row X).safe m
  let B := (K.modes p).safe m
  let C := (K.row Y).safe m
  let D := (K.modes q).safe m
  -- `weaveG` in `Schanuel.Circuit.Particle`
  let weave : (A ◇ B) ◇ C ◇ D ⇝ (A ◇ C) ◇ B ◇ D :=
    invG assocG ⨟ (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) ⨷ idG ⨟ assocG
  have eq : weave ⨟ g ⨷ idG = AdmissibleGate.perm (K.join X Y p q) := by
    dsimp only [g, weave]
    hatch!
    intros
    rfl
  erw [← eq]
  dsimp only [weave]
  erw [run_seq, run_seq, run_seq, run_inv_assoc, run_par, run_seq, run_seq, run_assoc, run_par,
    run_id, run_swap, run_id, run_inv_assoc, run_assoc, run_par, run_id]
  rfl

lemma serve_pack (P : SeedTable) (j : P.Tag)
    (x : S (((K.row (P.M j)).safe m) ◇ (K.row (P.E j)).safe m))
    (a : S (K.M.safe m)) :
    run (AdmissibleGate.perm (K.serve P j)) (x ⊠ a) =
      run (AdmissibleGate.perm (rowZip K.l (P.M j) (P.E j))) x ⊠ a := by
  let g : (K.row (P.M j)).safe m ◇ (K.row (P.E j)).safe m ⇝
      (K.row (P.M j × P.E j)).safe m := AdmissibleGate.perm (rowZip K.l _ _)
  have eq : g ⨷ (idG : K.M.safe m ⇝ _) = AdmissibleGate.perm (K.serve P j) := by
    dsimp only [g]
    hatch!
    intros
    rfl
  erw [← eq, run_par, run_id]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticPlans
