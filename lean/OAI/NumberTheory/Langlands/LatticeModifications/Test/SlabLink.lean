module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.SlabCone
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.TriCat.TriShift

/-!
# Shelter gives a spotlight link

Link staged packet beams to cone-of-mark beams, provided orthogonality
holds on an open neighbourhood of the real spotlight gap.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab Collapse _root_.CategoryTheory _root_.Filter Topology Probe.Pencil

private lemma connects_of_iso {T : DGCat.{0}} [Stable T]
    {X Y X' Y' : T.Obj} (i : X ≅ X') (j : Y ≅ Y')
    (h : Connects X' Y') : Connects X Y := by
  intro n hn
  have p := (DGCat.Shift.targetTri T X' Y' n).toEquiv.subsingleton_congr.mp (h n hn)
  refine (DGCat.Shift.targetTri T X Y n).toEquiv.subsingleton_congr.mpr ?_
  exact (Linear.homCongr ℚ i
    (TriCat.shift_iso (C := T.triCat) j n).some).toEquiv.subsingleton_congr.mpr p

variable {ι σ τ : Type} {S : Test ι} {k : Mark S.T} {F : Enh S.T S.T}
variable [Finite σ] [Finite τ]
variable {d : σ → ℕ} {s : Stencil σ ι} {α : Probe.Pencil d S.T}
variable {e : τ → ℕ} {t : Stencil τ ι} {β : Probe.Pencil e S.T}

private lemma gap (f : ι → ℝ) {z z' : ι → ℂ} (h : z' = z - rc f) (r : ℝ) :
    Probe.spot z' r - Probe.spot z r = f := by
  rw [h, spot_eq, spot_eq, map_sub, map_sub, re_rc, im_rc, sub_zero]
  abel

lemma Shelter.slab_link {f} (h : S.Shelter k f) (cone : k.SlabCone F)
    (A : S.Staged α s) (B : S.Staged β t) {u : σ → ℂ} {v : τ → ℂ}
    (g : t.route v = s.route u - rc f) :
    Linked α u (F.comp β) v := by
  refine linked_of_same fun r => ?_
  have c : Continuous (fun p : (σ → ℝ) × (τ → ℝ) =>
      t.realLabel p.2 - s.realLabel p.1) := by fun_prop
  have n := c.tendsto (Probe.spot u r, Probe.spot v r)
  simp only [Stencil.realLabel_spot, gap _ g, nhds_prod_eq] at n
  unfold Shelter at h
  obtain ⟨U,hU,V,hV,h'⟩ := mem_prod_iff.mp (n.eventually h)
  refine ⟨U,hU,V,hV,fun x hx y hy => ?_⟩
  obtain ⟨a,_,ha,⟨i⟩⟩ := A x
  obtain ⟨b,_,hb,⟨j⟩⟩ := B y
  refine connects_of_iso i (F.h.mapIso j) ?_
  obtain ⟨_,tr⟩ := cone.vertex (S.gen.obj b)
  apply @h' (Probe.real x, Probe.real y) ⟨hx,hy⟩ a b _ _ _ tr
  simp [ha,hb]

end OAI.NumberTheory.Langlands.LatticeModifications.Test
