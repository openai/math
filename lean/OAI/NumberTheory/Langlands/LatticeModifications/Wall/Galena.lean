module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cable
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.Tether

/-!
Euler cuts on a course.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [CycleAPI k] [FlatAPI k] [EulerAPI k] [CarrierAPI k]
    [ChartChow k] [ChartDimAPI k] [ECyAPI k]
variable {T G X Y U V : Space k} {m n : ℤ}

lemma galena {L : QC X} (l : L.HasRank 1) (s : L.Sec)
    (hx : PerfectQP X)
    (hy : Charted Y) (dy : DimLE Y n)
    {j : Y ⟶ X} (hj : ClosedImm j) (w : s.zeroSet ⊆ Set.range (ptMap j))
    (z : ECy X (n + 1)) :
    letI := hx.good
    ECy.eval (𝟙 X) (ECy.push j (ECy.cap (eulerAt s j) n z)) =
      (chern L 1).eval (ECy.eval (𝟙 X) z) := by
  have h := PQPProper.of_closedImm hy hx.charted hj
  have := hx.good
  have d : (eulerAt s j).HasDegree (n+1-n) := by
    simpa using eulerAt_degree l s hj.carries w
  rw [ECy.eval_push h hx.chart (.id_horiz _),
    ECy.eval_cap hx.charted hy h.rep dy d hx.chart (.id_horiz _),
    ← eulerAt_top l s hj.carries w, Op.post_eval _ (ChartChowAPI.bproper h hy hx.charted) (.id _)]
  rfl

namespace Course
variable {r : G ⟶ T} {α : Op r} (c : Course α (m-n))
variable {f : X ⟶ T} {a : U ⟶ G} {u : U ⟶ X} (t : IsPullback a u r f)
variable {j : Y ⟶ X} {i : V ⟶ U} {v : V ⟶ Y} (p : IsPullback i v u j)
include c

lemma galena_cross {L : QC X} (l : L.HasRank 1) (s : L.Sec)
    (hx : Charted X) (dx : DimLE X (n+1)) (hy : Charted Y) (dy : DimLE Y n)
    (hj : ClosedImm j) (w : s.zeroSet ⊆ Set.range (ptMap j))
    (z : ECy X (n+1)) :
    ECy.cap (α.base (p.paste_horiz t)) m (ECy.cap (eulerAt s j) n z) =
      ECy.cap (eulerAt (s.pull u) i) m (ECy.cap (α.base t) (m+1) z) := by
  rw [← eulerAt_base l s hj.carries w p.flip, ← Op.base_base]
  refine ECy.cap_comm hx (c.stays t hx) hy (c.stays (p.paste_horiz t) hy)
    (c.base t).rep (PQPProper.of_closedImm hy hx hj).rep
    (((c.base t).dim hx (by omega)).mpr dx) dy
    ((c.dim_aboard (p.paste_horiz t) hy).mpr dy) (by omega) ?_ ?_ p _
  · simpa using (c.base t).degree
  · simpa using eulerAt_degree l s hj.carries w

end Course
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
