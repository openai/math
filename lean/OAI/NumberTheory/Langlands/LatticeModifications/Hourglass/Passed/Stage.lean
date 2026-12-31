module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pass
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut
import OAI.NumberTheory.Langlands.Cube.LayerEff
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Reading raw cube diagrams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


open Stock DG Cube _root_.CategoryTheory cpx

variable [Serre.Available.{0}] {S : Stock M} {u : Sheet M.N Idle} {D : Sheet M.N Idle → Prop}
  {n : ℕ}

namespace Passed

variable {X : Board M Idle n}

/-- Read a cube, given commutation on raw representatives. -/
def diagram (a : Passed S u D) (c : X.Comm S.U)
    (h : ∀ v, BroadL M S.s (mixed I) (X.obj v)) (d : ∀ v, D (X.obj v)) :
    Vtx n ⥤ S.reader.heart.C where
  obj v := S.reader.obj (u * X.obj v)
  map e := S.see _ _ ((X.map (Cube.le e)).wl u.box)
  map_id v := by
    rw [← see_id (a.fit (h v) (d v))]
    exact S.see_same (by simpa using! (c.id v).wl u.box)
  map_comp {v w x} f g := by
    rw [see_comp (a.fit (h v) (d v)) (a.fit (h w) (d w)) (a.fit (h x) (d x))]
    symm
    rw [← MX.wl_seq]
    exact S.see_same ((c.seq ..).wl u.box)

/-- Cubical acyclicity on raw representatives of a prescribed relation:
no interpretation as arrows of the category needed. -/
theorem stage (a : Passed S u D) (p : S.MarkedPositive X)
    (c : X.Comm S.U)
    (h : ∀ v, BroadL M S.s (mixed I) (X.obj v)) (d : ∀ v, D (X.obj v)) :
    Acyclic (tot (a.diagram c h d)) := by
  rw [acyclic_tot_iff]
  exact a.exact p h d

theorem switch (a : Passed S u D) {X : Board M Idle 1}
    (p : S.MarkedPositive X) (c : X.Comm S.U)
    (h : ∀ v, BroadL M S.s (mixed I) (X.obj v)) (d : ∀ v, D (X.obj v)) :
    IsIso (S.see (u * X.obj ⊥) (u * X.obj ⊤) ((X.map bot_le).wl u.box)) :=
  Taut.invertible (a.diagram c h d) (a.stage p c h d)

end Passed

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
