module

public import OAI.NumberTheory.Langlands.WireSys.Emb.RootGen
public import OAI.NumberTheory.Langlands.WireSys.Root
import OAI.NumberTheory.Langlands.CocycleBalance
import OAI.NumberTheory.Langlands.WireSys.EmbZorn
import OAI.NumberTheory.Langlands.WireSys.Order
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Extending embeddings through root hulls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

open MeasureTheory.Langlands

open scoped Ac


universe v

variable {C : Ac.{v}} [Tensor C] {R S T E : WireSys C} {X Y : C}

attribute [local instance 90] polishSpace_of_lc

variable [S.Independent] [S.Attained]

theorem rootTransfer_toRootHull (f : R.Emb S) : f.RootTransfer f.toRootHull := by
  rintro G _ _ _ _ _ X p hp ⟨u,hu⟩
  obtain ⟨v,rfl⟩ := (f.captures_rootHull.root hp hu).exists_lift
  refine ⟨v, ?_⟩
  rw [← f.rootHull.incl.label_splits, ← comp_label, incl_comp_toRootHull]
  exact hu

theorem rootGen_toRootHull (f : R.Emb S) : f.toRootHull.RootGen := by
  intro U ha h
  have e : f.Captures (f.rootHull.incl.image U) := by
    refine ⟨?_, ?_⟩
    · simpa [← range_comp] using f.rootHull.incl.gc_image_comap.monotone_l h.base
    intro G _ _ _ _ _ X p u hp hu
    obtain ⟨v,rfl⟩ := (f.captures_rootHull.root hp hu).exists_lift
    rw [hasLabel_image_label]
    apply h.root hp
    rw [← f.rootHull.incl.label_splits, ← comp_label, incl_comp_toRootHull]
    exact hu
  have le := rootHull_le (f.rootHull.incl.attainClosed_image ha (attainClosed_range _)) e
  apply top_unique
  rw [← f.rootHull.incl.comap_image U, ← image_le_iff, image_top, range_incl]
  exact le

variable [T.Independent] [T.Attained] (eff : EffectiveTheorem.{v})
include eff

/-- An embedding of a subsystem extends provided all root questions over the base
transfer to the target. -/
theorem RootGen.extend_over {f : E.Emb S} {g : E.Emb T} (i : R.Emb E)
    (hf : (f.comp i).RootGen) (ht : (f.comp i).RootTransfer (g.comp i)) :
    ∃ e : S.Emb T, e.comp f = g := by
  obtain ⟨U,d,e,ha,rfl,rfl,hm⟩ := exists_maximal_extension f g
  let b := d.comp i
  rw [comp_assoc] at hf
  rw [comp_assoc, comp_assoc] at ht
  have h : (U.incl.comp b).Captures U := by
    refine ⟨by simpa using U.incl.range_comp_le b, ?_⟩
    intro G _ _ _ _ _ X p u hp hu
    have hs : T.CanSplit X ((e.comp b).label p) := ht hp ⟨u,hu⟩
    rw [comp_label] at hs hu
    have hb := hp.emb b
    obtain ⟨k,hk⟩ := (hu.isRoot_toHullLabel hb.pos).extension eff hb e hs
    exact (U.incl.hullLabel_has u).mono (hm _ k (incl_comp_toHullLabel ..) hk)
  have hs : U.incl.Surjective := by
    rw [surjective_iff, range_incl]
    exact hf U.attainClosed_of_attained h
  refine ⟨e.comp (U.incl.inv hs), ?_⟩
  rw [comp_assoc, ← comp_assoc (U.incl.inv hs), inv_comp, id_comp]

theorem RootGen.extend {f : R.Emb S} {g : R.Emb T}
    (hf : f.RootGen) (ht : f.RootTransfer g) :
    ∃ e : S.Emb T, e.comp f = g :=
  RootGen.extend_over eff (.id R) (by simpa) (by simpa)

end OAI.NumberTheory.Langlands.WireSys.Emb
