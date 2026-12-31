module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Branches
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-!
# Dimension bounds and assembly of geometry

Assuming the two local regularity proofs.
-/

noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross

open Langlands
open Langlands.AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

open Euler (ProperDim)

variable {d r : ℕ} {f : T ⟶ U}

lemma bound (hu : ProperDim U d) (p : U.Pt) : dimCl p ≤ d :=
  WithBot.coe_le_coe.mp ((dimCl_le_dim p).trans hu.dim_le)

lemma outside_top (hf : ClosedImm f) (ht : ProperDim T d) (h : d < r)
    (p : U.Pt) (hp : iDim p = r) :
    p ∈ outside f := by
  rintro ⟨q, rfl⟩
  have hq := ENat.toNat_le_toNat (bound ht q) (ENat.natCast_lt_top d).ne
  rw [ENat.toNat_natCast] at hq
  rw [iDim, dimCl_of_closedEmbedding hf.pt] at hp
  omega

lemma proj_proper (hu : ProperDim U d) (hf : Proper f) : Proper (toPt T) :=
  hf.comp hu.proper

lemma formula (hu : ProperDim U d) (hf : Proper f)
    (p : U.Pt) (q : (fiber f p).Pt) :
    dimCl (ptMap (fiber.ι f p) q) = dimCl p + dimCl q := by
  have aux {X Y : Space k} {g : X ⟶ Y} (h : Proper g) :=
    h.finiteType.locallyFiniteType.locallyFiniteExpansion
  exact (aux hf).dimCl_formula (aux (proj_proper hu hf)) (aux hu.proper) p q

lemma proper_fiber (hu : ProperDim U d) (hf : Proper f) (hd : FibersPureDim f r) :
    ProperDim T (d + r) := by
  refine ⟨proj_proper hu hf, dim_le_iff.mpr fun x => WithBot.coe_le_coe.mpr ?_⟩
  generalize e : ptMap f x = p
  obtain ⟨q, rfl⟩ := fiber.exists_pt f p x e
  have : IsScheme (fiber f p) :=
    hf.finiteType.locallyFiniteType.representable (fiber.isPullback f p)
  obtain ⟨y, hmin, hq⟩ := pt_exists_isMin_scheme q
  rw [formula hu hf, Nat.cast_add]
  exact add_le_add (bound hu p) ((dimCl_le hq).trans_eq (hd.fiber p y hmin))

lemma proper_pb [Grass.API] (hu : ProperDim U d) {M : QC U} (h : M.HasRank r) :
    ProperDim (ProjB M) (d + (r - 1)) := by
  simpa only [one_mul] using proper_fiber hu
    (Grass.proper_π h.isBundle.isFinite 1) (Grass.fibersPureDim_π h 1)

lemma single_fiber {s : Set U.Pt} (h : IsoOver f s) {p : U.Pt} (hp : p ∈ s)
    (q : (fiber f p).Pt) : dimCl q = 0 := by
  have : Mono (fiber.proj f p) := by
    let sq := fiber.isPullback f p
    rw [Space.mono_iff_injective]
    intro A x y e
    refine sq.app_ext ?_ e
    have un := h ((ofResidue p).app ((fiber.proj f p).app y))
      (fun _ => by rw [← ptMap_point, ptMap_ofResidue]; exact hp)
    exact un.unique ((sq.w_app x).trans (congrArg _ e)) (sq.w_app y)
  have one (q' : (fiber f p).Pt) : q' = q :=
    injective_ptMap (fiber.proj f p) ((ptSpec _).injective (Subsingleton.elim _ _))
  exact dimCl_eq_zero.mpr fun q' _ => (one q').le

lemma proper_graph (hu : ProperDim U d) (hf : Proper f)
    {E Z : Space k} {e : E ⟶ T} {g : E ⟶ Z} {z : Z ⟶ U}
    (pb : IsPullback e g f z) (he : ClosedImm e) (h : IsoOver f (outside z))
    (goodE : ProperDim E r) (hr : r ≤ d) :
    ProperDim T d := by
  refine ⟨proj_proper hu hf, dim_le_iff.mpr fun x => WithBot.coe_le_coe.mpr ?_⟩
  generalize eq : ptMap f x = p
  by_cases hp : p ∈ Set.range (ptMap z)
  · obtain ⟨y, rfl⟩ := hp
    obtain ⟨w, rfl, -⟩ := pb.exists_pt x y eq
    rw [dimCl_of_closedEmbedding he.pt]
    exact (bound goodE w).trans (Nat.cast_le.mpr hr)
  · obtain ⟨q, rfl⟩ := fiber.exists_pt f p x eq
    rw [formula hu hf, single_fiber h hp, add_zero]
    exact bound hu p

lemma Inc.projective [Grass.API] [AmpleAPI] {M : QC U} (X : Line U) (a : M ⟶ X.sheaf)
    (hr : M.HasRank r) :
    ProjMap (Inc.proj a) := by
  have pg := Grass.projMap hr.isBundle.isFinite 1
  obtain ⟨_, h⟩ := pg.exists_relAmple
  have i := Inc.closed_locus X a
  exact ⟨i.finiteMap.proper.comp pg.proper, _, h.pull i.affine.quasiAffine⟩

namespace Frame
namespace Regular

variable {F : Frame m U} (H : F.Regular)
include H

lemma goodZ : ProperDim F.Z m :=
  ⟨proj_proper H.good F.center.closed.finiteMap.proper, H.dimZ⟩

lemma goodE [Grass.API] : ProperDim F.E (2 * m - 1) := by
  have := H.pos
  rw [show 2 * m - 1 = m + (m - 1) by omega]
  exact proper_pb H.goodZ (F.y.krk.pull F.z)

public lemma graph [Grass.API] [AmpleAPI] (h : F.RegularGraph) : F.Geometry := by
  have := H.pos
  have pj : ProjMap F.π := Inc.projective _ F.alpha F.y.krk
  exact {
    goodZ := H.goodZ
    closedZ := F.center.closed
    openZ := F.center.closed.pt.isClosed_range.isOpen_compl
    topZ := outside_top F.center.closed H.goodZ (by omega)
    sameZ := F.sameZ
    goodG := proper_graph H.good pj.proper F.center.pb F.center.closed_exc
      F.center.off H.goodE (by omega)
    goodE := H.goodE
    proj := pj
    into := Inc.closed_locus _ F.alpha
    off := F.center.off
    blowup := h.blowup
    pb := F.center.pb
    cut := h.cut
  }

lemma split [Grass.API] (R : F.Extension) : Split R.graph R.vert (2 * m) := by
  have := H.pos
  refine ⟨R.graph_zero.closed, R.center.closed_exc, R.off_vert, R.off_graph,
    fun p hp => ?_⟩
  by_cases h : p ∈ Set.range (ptMap R.graph)
  · left
    obtain ⟨g, rfl⟩ := h
    rintro ⟨v, e⟩
    obtain ⟨w, rfl, -⟩ := R.intersection.exists_pt g v e.symm
    have hw : ClosedImm (F.exc ≫ R.graph) :=
      F.center.closed_exc.comp R.graph_zero.closed
    exact outside_top hw H.goodE (by omega) _ hp ⟨w, ptMap_comp ..⟩
  · exact .inr h

public lemma incidence [Grass.API] [AmpleAPI] {R : F.Extension} (h : R.RegularVert) :
    R.Geometry := by
  have pj : ProjMap R.π := Inc.projective _ R.alpha R.rk
  have v : ProperDim R.V (2 * m) := by
    rw [show 2 * m = m + ((m + 1) - 1) by omega]
    exact proper_pb H.goodZ (R.rk.pull F.z)
  exact {
    goodI := proper_graph H.good pj.proper R.center.pb R.center.closed_exc R.center.off v le_rfl
    goodV := v
    proj := pj
    into := Inc.closed_locus _ R.alpha
    off := R.center.off
    pb := R.center.pb
    split := H.split R
    cut := h.cut
  }

end Regular
end Frame
end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
