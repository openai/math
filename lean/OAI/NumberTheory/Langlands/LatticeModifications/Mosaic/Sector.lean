module

public import OAI.NumberTheory.Langlands.AG.PortPatch.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.EyeGeometry
public import OAI.NumberTheory.Langlands.AG.Wrap
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TileClosed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.ColoringTint
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Postmark sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open Langlands

open Langlands.AG Space _root_.CategoryTheory uBranch Set

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {w : List (Step n E)} (c : Mosaic w)
variable {a t l : ℕ} (r : MarkRange w a t l)
variable (h : palette.Wrap (pieceProject p k σ w a t l))
variable (z : Postmark p k n σ a)

/-- Seal map onto the palette from the sector. -/
def chromaSeal := c.glance r z ≫ h.mark

def chroma : Set (palette (pieceProject p k σ w a t l) Unit).Pt :=
  range (ptMap (c.chromaSeal r h z))

lemma chroma_cap : c.chroma r h z ⊆ palette.cap (pieceProject p k σ w a t l) Unit :=
  range_subset_iff.mpr fun _ => by rw [chromaSeal,ptMap_comp]; exact h.mem _

variable (p k σ l) in
lemma closedLid : ClosedImm (c.lid p k σ l) :=
  (c.tileChainIncidence p k).base (c.eye_pb ..)

variable (p k σ a t l) in
lemma closedGlimpse : ClosedImm (c.glimpse p k σ a t l) :=
  (closedLid ..).base (c.views_pb ..).flip

variable [Pristine p k n E]

variable [PostmarkAPI p k n E]

omit [Pristine p k n E] in
lemma closedGlance : ClosedImm (c.glance r z) :=
  (c.closed_select ..).comp (closedGlimpse ..)

lemma patch :
    PortPatch (palette.proj _ _) (c.lid p k σ l) (c.chromaSeal r h z) (c.look r z) :=
  ⟨closedLid .., h.classifier.diagonal,
    by rw [chromaSeal,Category.assoc,h.comm,c.glance_pieceProject],
    (c.closedGlance ..).comp h.classifier.closedImm, c.etale_look ..⟩

variable {X : Space k} (g : X ⟶ palette (pieceProject p k σ w a t l) Unit)

lemma patch_clopen
    (focus : range (ptMap (g ≫ palette.proj _ _)) ⊆ range (ptMap (c.lid p k σ l))) :
    IsClopen (ptMap g ⁻¹' c.chroma r h z) := by
  refine ⟨((c.patch r h z).closed.pt.isClosed_range.preimage (continuous_ptMap _)),?_⟩
  apply isClosed_compl_iff.mp
  have u : ∀ x, ptMap g x ∈
      ptMap (palette.proj _ _) ⁻¹' range (ptMap (c.lid p k σ l)) :=
    fun x => by rw [mem_preimage, ← ptMap_comp]; exact focus (mem_range_self x)
  convert (c.patch r h z).shade.preimage (continuous_ptMap g) using 1
  ext x
  exact (and_iff_right (u x)).symm

omit [Pristine p k n E] in
lemma chroma_cover {x}
    (focus : ptMap (palette.proj (pieceProject p k σ w a t l) Unit) x ∈
      range (ptMap (c.lid p k σ l)))
    (hx : x ∈ palette.cap _ _) :
    ∃ z, x ∈ c.chroma r h z := by
  have surj : palette.cap _ _ ⊆ range (ptMap h.mark) :=
    palette.cap_subset fun _ _ _ y _ ht p => ⟨point y p, by
      rw [ptMap_point, (h.picked y).ext ht]⟩
  obtain ⟨y,rfl⟩ := surj hx
  rw [← ptMap_comp,h.comm] at focus
  obtain ⟨v,rfl⟩ : y ∈ range (ptMap (c.glimpse ..)) := by
    rw [(c.views_pb ..).range_ptMap]; exact focus
  obtain ⟨z,b,rfl⟩ := c.cover_select r v
  exact ⟨z,b,by simp only [chromaSeal, glance, ptMap_comp]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
