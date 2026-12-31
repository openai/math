module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.MeadowOpen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Brooke

variable (R : Roster) [ChartDimAPI R.k] [MeadowQP R.toGround] [Sound R]

public lemma meadow_small (I : Type) [Fintype I] : DimLE (R.meadow I) (Fintype.card I) := by
  have chart (i : Type) [Fintype i] := (MeadowQP.pqp (G:=R.toGround) i).charted
  refine Fintype.induction_empty_option
    (P := fun I => DimLE (R.meadow I) (Fintype.card I)) ?_ ?_ ?_ I
  · intro A B _ e ih
    let := Fintype.ofEquiv B e.symm
    rw [← Fintype.card_congr e]
    exact (chart _).dimLE_etale (chart _)
      (ChartedAPI.etale_isIso (Ground.meadow.reindexIso e).inv) ih
  · obtain ⟨E'⟩ : Nonempty (R.meadow PEmpty ≅ pt R.k) :=
      ⟨{
        hom := toPt _
        inv := ⟨fun _ i => i.elim,fun _ _ => funext fun i => i.elim⟩
        hom_inv_id := hom_ext fun _ _ => funext fun i => i.elim
        inv_hom_id := Subsingleton.elim .. }⟩
    simp only [Fintype.card_pempty, Nat.cast_zero]
    exact (chart _).dimLE_etale (PerfectQP.pt ..).charted (ChartedAPI.etale_isIso E'.hom) Sound.point
  · intro A _ ih
    let f : R.meadow (Option A) ⟶ R.line := ⟨fun v => v none, fun _ _ => rfl⟩
    have sq : Rect (Ground.meadow.reindex some) f := by
      refine isPullback_of_app (Subsingleton.elim ..) ?_ ?_
      · intro Z x y e e'
        exact funext fun i => by cases i with
          | none => exact e'
          | some i => exact congrFun e i
      · intro Z x y _
        exact ⟨fun i => i.elim y x,rfl,rfl⟩
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    exact Sound.rect_dim sq (chart _) Bay.line.charted ih Sound.line_dim

public lemma loft_small (S : Shape R) (l : ℕ) [NeZero l] :
    PerfectQP (S.loft l) ∧ DimLE (S.loft l) (Fintype.card (S.Wing l)) := by
  have hy := MeadowQP.pqp (G:=R.toGround) (S.Wing l)
  have hx := hy.openImm Shape.loft_open.2
  exact ⟨hx,hx.charted.dimLE_etale hy.charted Shape.loft_open.2.etale (meadow_small R _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
