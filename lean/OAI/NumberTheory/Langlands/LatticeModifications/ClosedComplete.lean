module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClosedMarkerAPI.ClosedLift
import OAI.NumberTheory.Langlands.LatticeModifications.PieceComplete
import OAI.NumberTheory.Langlands.AG.InvSystem.Integral

/-! The bounded full marker branch is integral. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]

lemma closedMarkerAPI [MarkerAPI p k n E] : ClosedMarkerAPI p k n E where
  integral σ w a := by
    let s i := MarkRange.threshold w a + i
    have mono : Monotone (fun i => (s i : ℕ∞)) :=
      fun _ _ h => Nat.cast_le.mpr (Nat.add_le_add_left h _)
    have high (i : ℕ) : (i : ℕ∞) < s i := Nat.cast_lt.mpr (by unfold s MarkRange.threshold; omega)
    have r i : MarkRange w a (s i) ⊤ := MarkRange.level_iff.mpr ⟨Nat.le_add_right ..,le_top⟩
    let T : InvSystem k ℕ := {
      obj := fun i => piece p k σ w a (s i) ⊤
      map := fun e => lowerOver _ (mono e) le_rfl
      map_refl := fun _ => lowerOver_refl ..
      map_trans := fun _ _ => lowerOver_lowerOver .. }
    have l : T.IsLimit (X := piece p k σ w a ⊤ ⊤) (fun _ => lowerOver _ le_top le_rfl) := by
      refine ⟨fun _ => lowerOver_lowerOver .., fun x h => ?_, fun _ _ => uBranch.separated high r⟩
      obtain ⟨y,-,m⟩ := uBranch.complete mono high r ((project ..).app (x 0)) x (fun i => by
        have v : (lowerOver _ (mono i.zero_le) le_rfl).app (x i) = x 0 := h i.zero_le
        rw [← v, ← comp_app,lowerOver_project,returnLeg.lower_refl,Category.comp_id])
        (fun i => h i.le_succ)
      exact ⟨y,m⟩
    have g := l.integralMap 0 (fun e =>
      (MarkerAPI.refine marked.mapsBounded_piece (r _) (r _) (mono e)).1.integralMap)
    have m := IntegralMap.comp g (MarkerAPI.piece_branch (r 0)).finiteMap.integralMap
    simpa only [lowerOver_project,returnLeg.lower_refl,Category.comp_id] using m

end OAI.NumberTheory.Langlands.LatticeModifications
