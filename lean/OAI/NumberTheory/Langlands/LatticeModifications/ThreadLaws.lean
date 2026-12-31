module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.TileOrientation
public import OAI.NumberTheory.Langlands.AG.GrassTower.GrassProperties
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-!
# Tile orientation normalization through thread
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] [Grass.API]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [TileOrientation p k n E]

variable (n E) in
/-- Tile orientation normalized to recover ordinary flag-variety
orientation. -/
class ThreadLaws : Prop where
  proper {w : List (Step n E)} (a : Mosaic w) :
    BEquiv (a.thread p k)
  orient_loom {w : List (Step n E)} (a : Mosaic w) :
    (a.tileOrient p k).post _ (a.thread_base p k) =
      flatOp (a.loom (latSpace.red p k n))

namespace Mosaic
variable [ThreadLaws p k n E] {w : List (Step n E)} (a : Mosaic w)

lemma thread_bequiv : BEquiv (a.thread p k) := ThreadLaws.proper a

lemma thread_post :
    (a.tileOrient p k).post _ (a.thread_base p k) =
      flatOp (a.loom (latSpace.red p k n)) :=
  ThreadLaws.orient_loom a

variable [FlatBasic k] [GrassChowAPI k] {S X Y : Space k}
  {b : S ⟶ latSpace p k n E} {x : X ⟶ a.tile p k} {f : X ⟶ S}
  {y : Y ⟶ a.rug p k} {g : Y ⟶ S}

lemma thread_post_base (P : IsPullback x f (a.tileBase p k) b)
    (Q : IsPullback y g (a.loom _) b)
    {t : X ⟶ Y} (e : x ≫ a.thread p k = t ≫ y) (w : t ≫ g = f) :
    BEquiv t ∧ ((a.tileOrient p k).base P).post t w = flatOp g := by
  have U : IsPullback x t (a.thread p k) y :=
    .of_bot (by rw [w,a.thread_base p k]; exact P) e Q
  have h := a.thread_bequiv p k
  refine ⟨h.base U, ?_⟩
  have z := (a.loom_rug p k).flat
  rw [← Op.post_base (e := a.thread_base p k) _ h.proper z.rep Q U w P,
      a.thread_post p k, flatOp_base z]

end Mosaic

end OAI.NumberTheory.Langlands.LatticeModifications
