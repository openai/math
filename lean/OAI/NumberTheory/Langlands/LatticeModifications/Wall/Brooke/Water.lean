module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Payload
import OAI.NumberTheory.Langlands.AG.ECy.Cap

/-!
# The étale cycle of an absolute operation
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z : Space k} {n m : ℤ} {α : AbsOp X}

lemma box_degree {a : Z ⟶ X} {b : Z ⟶ Y} (s : Rect a b)
    {β : AbsOp Y} (hα : α.HasDegree (-n)) (hβ : β.HasDegree (-m))
    {l : ℤ} (h : n + m = l) :
    (boxOp s α β).HasDegree (-l) := by
  rw [← h,neg_add]
  exact hα.thenAs (hβ.base _) _

variable [ChartChow k] [Good (pt k)] [ChowPointAPI k] [ChartDimAPI k] [ECyAPI k]

lemma eval_water (hx : PerfectQP X) (hα : α.HasDegree (-n)) :
    ECy.eval (𝟙 _) (waterOf α n) = α.eval (ptClass _) := by
  apply Classical.epsilon_spec (p := fun z : ECy X n => ECy.eval (𝟙 _) z = _)
  exact ECy.exists_eval_id hx (by simpa using hα.eval (pt_duality k).degree)

lemma cap_water (hx : PerfectQP X) (hy : PerfectQP Y)
    (dy : DimLE Y m) (hα : α.HasDegree (-n))
    {f : Y ⟶ X} {β : Op f} (hβ : β.HasDegree (n - m)) :
    ECy.cap β m (waterOf α n) = waterOf (α.chain β) m := by
  have d : (α.chain β).HasDegree (-m) := by
    rw [show -m = -n + (n-m) by omega]
    exact hα.thenAs hβ _
  let := hx.good
  let := hy.good
  apply ECy.eval_id_injective hy
  rw [ECy.eval_cap hx.charted hy.charted (hy.rep hx.charted _) dy hβ
    hx.chart (.id_horiz f), eval_water hx hα, eval_water hy d,
    Op.chain, Op.thenAs_eval _ _ _ (.of_good f)]
  rfl

lemma box_water (hx : PerfectQP X) (hz : PerfectQP Z)
    {a : Z ⟶ X} {b : Z ⟶ Y} (s : Rect a b)
    {β : AbsOp Y} (hα : α.HasDegree (-n)) (hβ : β.HasDegree (-m))
    {l : ℤ} (dz : DimLE Z l) (h : n + m = l) :
    waterOf (boxOp s α β) l = ECy.cap (β.base s.flip) l (waterOf α n) := by
  symm
  apply cap_water hx hz dz hα
  rw [show n - l = -m by omega]
  exact hβ.base _

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
