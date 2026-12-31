module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FairScore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI

/-!
# Spreading to a backdrop
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Weather Shape _root_.OAI.NumberTheory.Langlands.Witt Filter

variable {R : Roster} {S : Shape R} {D : CFF.FunctionField R.k}

private lemma restrictLocal {T : Finset D.Places} (y : S.Score (D.reg T)) (w) (h : w ∉ T) :
    ∃ z : S.Score (D.localRing w),
      z.map (D.localRing w).val.toRingHom = y.map (D.reg T).val.toRingHom := by
  have hi : D.reg T ≤ D.localRing w := fun _ hx => hx w h
  refine ⟨y.map (Subalgebra.inclusion hi).toRingHom, ?_⟩
  rw [← Score.map_comp]
  rfl

lemma exists_backdrop (x : S.RatStrings D.Generic) (w : D.Places) :
    ∃ T, w ∉ T ∧ ∃ b : Backdrop S D T, b.generic.strings = x := by
  obtain ⟨T,hw,y,hye,hyt,hyb⟩ := exists_main x w
  have hs (v : D.Places) : ∃ z : S.Score (D.localRing v),
      (z.map (D.localRing v).val.toRingHom).strings =
      (y.map (D.reg T).val.toRingHom).strings ∧
      (v ∉ T → z.map (D.localRing v).val.toRingHom = y.map (D.reg T).val.toRingHom) := by
    by_cases hv : v ∉ T
    · obtain ⟨z,hz⟩ := restrictLocal y v hv
      exact ⟨z,congrArg _ hz,fun _ => hz⟩
    obtain ⟨U,hU,u,hue,-⟩ := exists_main x v
    obtain ⟨z,hz⟩ := restrictLocal u v hU
    exact ⟨z,by rw [hz,hye,hue], fun h => (hv h).elim⟩
  choose z hz he using hs
  exact ⟨T,hw,⟨y,z,hz,he,hyt,hyb⟩,hye⟩

theorem spreadAPI : SpreadAPI where
  spread _ := exists_backdrop

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
