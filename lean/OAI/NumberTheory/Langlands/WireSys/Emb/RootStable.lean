module

public import OAI.NumberTheory.Langlands.WireSys.Emb.RootGen
public import OAI.NumberTheory.Langlands.WireSys.Emb.SplitBalanced
public import OAI.NumberTheory.Langlands.WireSys.Act
import OAI.NumberTheory.Langlands.WireSys.Emb.RootExtend
import OAI.NumberTheory.Langlands.CocycleBalance
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActTransport
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Root hulls are canonical
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

open MeasureTheory.Langlands

open scoped Ac


universe v

variable {C : Ac.{v}} [Tensor C] {R S T E : WireSys C} {X Y : C}

attribute [local instance 90] polishSpace_of_lc

variable [S.Independent] [S.Attained] {f : R.Emb S}

theorem stable_rootHull {G : Type*} [Monoid G] {a : S.RightAct G}
    (sta : a.Stable f.range) : a.Stable f.rootHull := by
  intro g
  change f.rootHull ≤ (a.act g).comap f.rootHull
  apply rootHull_le ((a.act g).attainClosed_comap (Sub.attainClosed_attain _))
  refine ⟨(fun _ _ hx => f.captures_rootHull.base (sta g hx)), ?_⟩
  intro H _ _ _ _ _ X p u hp hu
  have z := hu.emb (a.act g)
  have key : (a.act g).comp f = f.comp ((a.along f sta).act g) :=
    ext fun x => (a.app_along f sta g x).symm
  rw [← comp_label, key, comp_label] at z
  exact f.captures_rootHull.root (hp.emb _) z

theorem splitsBalanced_of_rootHull {i : T.Emb R} (h : (f.comp i).SplitsBalanced)
    (eq : f.toRootHull.Surjective) :
    i.SplitsBalanced := by
  intro G _ _ _ _ _ X p hp
  have z := h hp
  rw [comp_label] at z
  obtain ⟨u,hu⟩ := f.rootTransfer_toRootHull (hp.emb i) z
  have := hu.emb (f.toRootHull.inv eq)
  rw [← comp_label, inv_comp, id_label] at this
  exact ⟨_,this⟩

end OAI.NumberTheory.Langlands.WireSys.Emb
