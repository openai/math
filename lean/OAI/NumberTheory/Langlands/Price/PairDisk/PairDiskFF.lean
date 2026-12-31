module

public import OAI.NumberTheory.Langlands.Price.RelationAnalytic
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.PairDiskTransfer
import OAI.NumberTheory.Langlands.CastSummit
import OAI.NumberTheory.Langlands.Price.DiskSum
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.DG.ArrowDiag

/-!
# Disk criterion with fully faithful vertex functors

Identify a zero defect bound with existence of a price on the category
of arrows with the given vertex constraints. This permits use of the
gluing disk principle.
-/

namespace OAI.NumberTheory.Langlands.Price.PairDisk

open CategoryTheory Limits DG Metric

-- Vertex computations through multiple inclusions.
set_option backward.isDefEq.lazyProjDelta false

variable {E : DGCat.{0}} [Stable E]
    (R : Cast arrowGraph E) {P : ∀ i, Price (R.v i)}

private lemma zero (X : R.cat) (p : ℝ) {Q} (h : SumPrice Q P R.ev)
    (l : (P false).High p ((R.ev false).obj X)) (r : (P true).Low p ((R.ev true).obj X)) :
    X.obj.arr = 0 := by
  have t := Q.cut p X
  obtain ⟨a,b,k⟩ := t.ext
  have i := (R.exact false k).iso₁ ((h.map_cut false t).high_iff.mp l)
  have : IsIso (atV a.hom false) :=
    (R.atVtx false).inc.map_isIso ((R.ev false).map a)
  have z := (R.atVtx true).exact.isZero ((h.map_cut true t).low_iff.mp r)
  erw [← cancel_epi (atV a.hom false), ← arrow.naturality, z.eq_of_src (atV a.hom true) 0,
    comp_zero, comp_zero]

private lemma bound {Q} (h : SumPrice Q P R.ev) :
    (P false).PairBound (P true) (R.atVtx false).inc (R.atVtx true).inc 0 := by
  intro p X Y x y f
  rw [sub_zero] at y
  rw [← arrow.mk_arr f]
  exact zero R ⟨arrow.mk f, arrow.pair X.property Y.property⟩ p h x y

variable [Deformation]

private lemma cast : PairDisk (R.atVtx false).inc (R.atVtx true).inc := by
  intro p q z r hr hp hq b y hy cp cq n l m
  let g (w : ℂ) : ∀ i, Price (R.v i) := arrow.pair (p w) (q w)
  have bd (w) (hw : w ∈ sphere z r) : ∃ Q, SumPrice Q (g w) R.ev :=
    R.exists_pointwise (by rintro _ _ ⟨⟩; exact b w hw)
  obtain ⟨Q,h⟩ := bd y hy
  have c := Cast.complete (R := R) (P := g y) h (arrow.pair cp cq) (by rintro _ _ ⟨⟩; exact n)
  obtain ⟨_,_,t⟩ := h.fill (q := g) c (isCompact_closedBall z r) (arrow.pair hp hq)
    (fun w hw => arrow.pair (l w hw) (m w hw))
    (by rw [frontier_closedBall _ hr.ne']; exact bd)
    (mem_closedBall_self hr.le)
  exact bound R t

public theorem of_ff {C D : TriCat.{0}} {F : C ⥤ E.triCat} {G : D ⥤ E.triCat}
    [F.Full] [F.Faithful] [G.Full] [G.Faithful] (ef : TriCat.Exact F) (eg : TriCat.Exact G) :
    PairDisk F G := by
  let S : TriCat.Subworld E.triCat := ⟨F.essImage,ef.stable_essImage⟩
  let T : TriCat.Subworld E.triCat := ⟨G.essImage,eg.stable_essImage⟩
  have h : PairDisk S.inc T.inc := cast ⟨arrow.pair S T⟩
  let L : C ⥤ S.cat := F.toEssImage
  let M : D ⥤ T.cat := G.toEssImage
  have : L.IsEquivalence := inferInstanceAs F.toEssImage.IsEquivalence
  have : M.IsEquivalence := inferInstanceAs G.toEssImage.IsEquivalence
  exact h.pre (L := L) (M := M) (fun _ _ _ _ _ t => ef t) (fun _ _ _ _ _ t => eg t)

end OAI.NumberTheory.Langlands.Price.PairDisk
