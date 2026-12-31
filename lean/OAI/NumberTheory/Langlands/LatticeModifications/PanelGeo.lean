module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelPoint
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.RelativeLocal
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # One step identifies with a perfected Grassmannian -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
    (s : Step n E)

lemma panel_pe : PerfectEquiv p (panel p k s) :=
  fun _ _ => panel_bijective

variable [Grass.API]

omit [Finite E] in
lemma panel_zariski : Zariski (Grass (latSpace.red p k n s.factor) s.grRank) :=
  (Grass.representable_π ..).relZariski.dom

lemma panel_iso :
    IsIso (perfection.homLift p (panel p k s)) := by
  have := panel_zariski p k s
  have : PerfectLocal p ((latSpace p k n E).perfection p) :=
    PerfectLocal.of_iso p (asIso (perfection.proj ..)).symm
  have := perfectLocal_perfection p
    (Grass.representable_π (latSpace.red p k n s.factor) s.grRank)
  apply PerfectEquiv.isIso (p := p)
  refine PerfectEquiv.of_comp_right ?_ (.proj p _)
  simpa using panel_pe p k s

end OAI.NumberTheory.Langlands.LatticeModifications.chain
