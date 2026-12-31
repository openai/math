module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.GD.Temple
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # The robust basic locus -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {a : ℕ} {q : Eon}

/-- A full frame basic at a slot, i.e. lying over an
isocrystal admitting a marking there. -/
def Shape.heath (S : Shape R) (i : R.I) : Set (S.atlas ⊤).Pt :=
  ptMap (S.run S.fits_max ≫ S.slot _ i) ⁻¹' uAtlas.basic _ _ _ _ _

/-- Points which are basic under every lift of raw frames. -/
def Reed.heath (r : Reed S) (i : R.I) : Set r.Y.Pt :=
  { y | ∀ x, ptMap (S.forget le_top) x = ptMap r.base y → x ∈ S.heath i }

lemma Reed.Map.heath {r t : Reed S} (m : r.Map t) (i : R.I) :
    ptMap m.f ⁻¹' t.heath i ⊆ r.heath i := by
  intro y hy x e
  have h : m.f ≫ t.base = r.base ≫ S.forget m.eqv.le :=
    hom_ext fun _ z => m.base z
  apply hy
  rw [← ptMap_comp,h,ptMap_comp,← e,← ptMap_comp]
  exact congrArg (fun f => ptMap f x) (hom_ext fun _ _ => (Shape.forget_forget ..).symm)

def Shape.EnoughRadius (S : Shape R) (i : R.I) (a : ℕ) :=
  BasicBound R.p R.k R.σ (S.profile i).word a


namespace Eon.Valid

open Langlands

variable (h : q.Valid S a) (i : R.I) (x : (S.atlas ⊤).Pt) [MarkerAPI R.p R.k R.n R.E]

private lemma basicity :
    ptMap (S.forget le_top) x ∈ Set.range (ptMap (h.project i)) ↔
      ptMap (S.run S.fits_max ≫ S.slot _ i) x ∈ Set.range (ptMap
        (uBranch.pieceProject R.p R.k R.σ (S.profile i).word a q.t ⊤)) := by
  rw [(pb.isPullback ..).flip.range_ptMap,
    (MarkerAPI.atlas_cart marked.mapsBounded_piece (h.safe i) le_top).range_ptMap]
  have e : (S.run S.fits_max ≫ S.slot _ i) ≫ returnLeg.lower _ _ _ le_top =
      S.forget le_top ≫ h.path i :=
    congrArg (· ≫ S.slot _ i) (S.cross_run h.fits S.fits_max le_top le_top)
  rw [Set.mem_preimage,Set.mem_preimage,← ptMap_comp,← ptMap_comp,e]

lemma reach_out (r : S.EnoughRadius i a) (m : x ∈ S.heath i) :
    ptMap (S.forget le_top) x ∈ Set.range (ptMap (h.project i)) :=
  (h.basicity i x).mpr (BasicBound.subset_range r _ _ m)

lemma band_heath (α : Type) :
    h.band i α ⊆ (h.reed i α).heath i := by
  refine palette.cap_subset fun _ _ _ z _ p t x e => ?_
  obtain ⟨w,b⟩ := (h.basicity i x).mp ⟨point z t,by rw [e,ptMap_point,ptMap_point,← p.over]⟩
  rw [Shape.heath, Set.mem_preimage]
  exact b ▸ uBranch.project_basic marked.mapsBounded_piece ((h.safe i).increase le_top) w
end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! # Covering the basic locus with temples on a refinement -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Ordnance.Rig

variable {X Y : A.Rig}

def heath (X : A.Rig) (i : R.I) : Set X.farm.special.space.Pt :=
  ptMap X.farm.special.map ⁻¹' X.O.reed.heath i

lemma Arrow.heath (a : X.Arrow Y) (i : R.I) :
    ptMap a.special.map ⁻¹' X.heath i ⊆ Y.heath i := by
  intro y m
  apply a.map.layer.reed.heath
  change ptMap a.map.layer.sp (ptMap _ y) ∈ X.O.reed.heath i
  rw [← ptMap_comp, ← a.special.over, ptMap_comp]
  exact m

def Arrow.Clouds (a : X.Arrow Y) (i : R.I) :=
  ∃ t : Set Y.farm.special.gd.Pixel, t.Finite ∧
    (∀ z ∈ t, (z.map.trans a.special.gdMap).Temple) ∧
    ∀ y ∈ Y.heath i, ∃ z ∈ t, y ∈ z.set

end Ordnance.Rig

class Shape.Weather (S : Shape R) : Prop where
  clouds {A : Ordnance S} (s : A.Armed) (b : A.Body) (p : A.D.Portrait)
    (X : A.Rig) (i : R.I) : ∃ (Y : A.Rig) (a : X.Arrow Y), a.Clouds i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
