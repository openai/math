module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelGeo
import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
import OAI.AlgebraicGeometry.Langlands.Morphisms
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.QuasiCompact
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Chains are built from perfected Grassmannians -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] [Grass.API]
  (w : List (Step n E))

private lemma transfer (P : MorProp k) [BaseStable P] [CompStable P]
    (h : ∀ s : Step n E, P ((Grass.π (latSpace.red p k n s.factor) s.grRank).perfection p)) :
    P (src p k w) := by
  induction w with
  | nil => exact BaseStable.of_iso _ _
  | cons s w ih =>
    have := panel_iso p k s
    have v := CompStable.comp (CompStable.comp
      (BaseStable.of_iso P (perfection.homLift p (panel p k s))) (h s))
      (BaseStable.of_iso P (perfection.proj ..))
    erw [Category.assoc, Hom.perfection_proj, perfection.homLift_proj_assoc,panel_π] at v
    exact CompStable.comp (BaseStable.base (P := P) ih (isPullback p k [s] w).flip) v

lemma src_representable : Representable (src p k w) := by
  have : PerfectLocal p ((latSpace p k n E).perfection p) :=
    PerfectLocal.of_iso p (asIso (perfection.proj ..)).symm
  exact transfer p k w _ fun _ => (Grass.representable_π ..).perfection p

lemma src_separated : Separated (src p k w) :=
  transfer p k w _ fun _ => (Grass.separated_π ..).perfection p

omit [Grass.API] [Finite E] in
private lemma redFinite (e : E) : (latSpace.red p k n e).IsFinite :=
  fun _ x => ((latSpace.hasRank_red ..).isBundle x).finite

lemma src_universallyClosed : UniversallyClosed (src p k w) :=
  transfer p k w _ fun _ =>
    (Grass.proper_π (redFinite ..) _).universallyClosed.perfection p

lemma src_quasiCompact : QuasiCompact (src p k w) :=
  transfer p k w _ fun _ =>
    (Grass.proper_π (redFinite ..) _).finiteType.quasiCompact.perfection p

end OAI.NumberTheory.Langlands.LatticeModifications.chain
