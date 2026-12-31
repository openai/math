module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex.Cord

/-! Pulling the price line -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt

open _root_.CategoryTheory AG Space GD

variable {R : Roster} {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+}

private lemma eqn {X Y : Space R.k} {G : GD X} {H : GD Y} {f g : X ⟶ Y}
    (F : G.Map H f) (F' : G.Map H g) (e : f = g) (h : F.arr = F'.arr) :
    linePull F = linePull F' := by
  subst e; cases F; cases F'; cases h; rfl

private lemma gate (L : c.Latch T n) :
    linePull L.cloak.Q.gdMap =
      linePull (L.cloak.q_equivariant.map.trans L.M.special.baseMap) := by
  refine eqn _ _ L.cloak.q_base.symm (Space.hom_ext fun _ x => Reframe.Arrow.ext ?_ ?_)
  · exact congrArg (fun u => u.app x.src) L.cloak.q_base.symm
  · exact (Actor.lower_lower ..).symm

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
variable [ChartChow R.k] [Good (pt R.k)] [ChainOrientation R.p R.k R.n R.E]

variable {L : c.Latch T n} {P : c.Codex} (g : L.Gilt P)

lemma pull_trimCord (B : S.Batan) (v) :
    linePull g.act (P.trimCord B v) =
      linePull L.cloak.q_equivariant.map (L.thread v.1 + v.2 • L.tip) := by
  rw [Codex.trimCord, map_add, map_smul, g.tip, map_add, map_smul]
  congr 1
  rw [← linePull_trans,
    eqn _ (L.cloak.Q.gdMap.trans (S.bridgeMap g.fits)) g.sq.w.symm g.arr.symm,
    linePull_trans, B.bridgePrice, gate]
  exact linePull_trans L.cloak.q_equivariant.map L.M.special.baseMap _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt
