module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift

import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

/-!
# Perfect coordinates for the yacht contraction
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift

open Langlands

open Langlands.AG Space Shape WP
attribute [local instance_reducible] Fan.yacht

lemma changeChart {k : Type} [Field k] {X Y Z : Space k}
    {i : X ⟶ Z} {j : Y ⟶ Z} (hi : OpenImm i) (hj : OpenImm j)
    (e : Set.range (ptMap i) = Set.range (ptMap j)) : ∃ a : X ≅ Y, a.hom ≫ j = i := by
  have := hi.mono
  have := hj.mono
  obtain ⟨a, ea⟩ := hj.exists_lift i e.le
  obtain ⟨b, eb⟩ := hi.exists_lift j e.ge
  exact ⟨⟨a, b, (cancel_mono i).mp (by simp [eb, ea]), (cancel_mono j).mp (by simp [ea, eb])⟩, ea⟩

variable {R : Roster} {S : Shape R} (f : Fan S)

structure Helm where
  iso : f.yachtOpen.space ≅ (Floe S).perfection R.p
  tie : iso.hom ≫ (inlet f).perfection R.p = f.yachtOpen.ι

lemma inlet_range :
    Set.range (ptMap (inlet f)) = (boundary f.w (rays S)).nonvanishing := by
  -- via Pivot.u cover
  rw [inlet, affι, ptMap_comp', Set.range_comp]
  let t := Pivot.u (E := rays S)
  have e : Set.range (ptMap (t.cover f.w)) = Set.univ :=
    (ptHomeo (asIso (t.cover f.w))).surjective.range_eq

  rw [e, Set.image_univ]
  exact range_ptMap_onSet _

lemma yachtOpen_imm : OpenImm f.yachtOpen.ι :=
  openImm_onSet (f.yachtU.isClosed_zeroSet f.yachtLine.isLine.isBundle).isOpen_compl

lemma exists_helm : Nonempty (Helm f) := by
  have h : OpenImm (inlet f) := openImm_affι ..
  obtain ⟨a, e⟩ := changeChart (yachtOpen_imm f) (h.perfection R.p) (by
    erw [Fan.yachtOpen, range_ptMap_onSet, (h.cartesian R.p).range_ptMap,
      inlet_range, Fan.yachtU, QC.Sec.zeroSet_pull, QC.Sec.zeroSet_eq, Set.preimage_compl,
      compl_compl]
    rfl)
  exact ⟨a, e⟩

namespace Helm
variable {f} (h : Helm f)

abbrev delta :=
  h.iso.hom ≫ (steer f).perfection R.p ≫ inv (R.meadowPerf S.Rung)
abbrev shore :=
  (dip S).perfection R.p ≫ h.iso.inv
abbrev sound (f : Fan S) :=
  (run f).perfection R.p ≫ inv (R.meadowPerf S.Rung)

lemma shore_ι :
    h.shore ≫ f.yachtOpen.ι = (dock f).perfection R.p := by
  rw [shore, Category.assoc, ← h.tie, Iso.inv_hom_id_assoc]
  exact (Hom.perfection_comp ..).symm

lemma sq : IsPullback h.shore (𝟙 _) h.delta (sound f) := by
  have a := (swirl_pb f).perfection R.p
  rw [Hom.perfection_id] at a
  exact a.of_iso (.refl _) h.iso.symm (.refl _) (asIso (R.meadowPerf S.Rung)).symm
    rfl rfl (by simp [delta]) rfl

abbrev map := h.iso.hom ≫ perfection.proj R.p _

lemma map_inlet : h.map ≫ inlet f = f.yachtOpen.ι ≫ f.yachtProj := by
  rw [← h.tie]
  rfl

lemma shore_map : h.shore ≫ h.map = perfection.proj R.p _ ≫ dip S := by
  rw [shore, map, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

lemma delta_flat : h.delta ≫ R.meadowFlat _ = h.map ≫ steer f := by
  simp only [Ground.meadowFlat, delta, Category.assoc, IsIso.inv_hom_id_assoc]
  rfl

end Helm

abbrev sails (S : Shape R) := DirSpace.O1 S.sailForms

abbrev Rope (i : S.Panel) : QC.Line (Hull f) := onSpace f.w (sails S) i

def reeve (j : S.Panel) {A} (x : Hull f A) (v : (Rope f j).dual.sheaf.obj x)
    (i : S.Seat j) : A :=
  (show (Rope f j).sheaf.obj x →ₗ[A] A from v)
    ((DirSpace.q _ j).app ((π f.w _).app x) (Pi.single i 1))

lemma vi_dry (i : S.Panel) :
    Set.range (ptMap (dip S)) ⊆ (vi (sails S) i).zeroSetᶜ := by
  rw [QC.Sec.zeroSet_eq, compl_compl, nonvanishing_vi]
  rintro _ ⟨z, rfl⟩
  cases z with | point A x p => exact Set.mem_iInter.mp (x.property p) i

lemma reeve_section {X : Space R.k} (a : X ⟶ Floe S) (u : X ⟶ Hull f)
    (e : a ≫ inlet f = u) (j : S.Panel) :
    ∃ v : ((Rope f j).dual.pull u).sheaf.Sec,
      (edgeLine f.w (sails S) j).pull u =
        (((Rope f j).dual.pull u).powSec v (f.w.mult j)).tensor
          ((boundary f.w _).pull u) ∧
      (∀ {A} (x : X A) (i : S.Seat j),
        ((a ≫ steer f).app x).2 (toRung ⟨j.1, j.2, i⟩) =
          reeve f j (u.app x) (v.eval x) i) ∧
      ptMap a ⁻¹' Set.range (ptMap (dip S)) ⊆ v.zeroSetᶜ := by
  subst u
  refine ⟨(vi (sails S) j).pull a, ?_, fun x i => steer_coord f (a.app x) j i, ?_⟩
  · have q := congrArg (QC.Sec.pull a) (aff_edgeLine f.w (sails S) j)
    erw [QC.Sec.pull_tensor, QC.Line.pull_powSec] at q
    exact q
  · change _ ⊆ ((vi (sails S) j).pull a).zeroSetᶜ
    rw [QC.Sec.zeroSet_pull]
    exact Set.preimage_mono (vi_dry j)

lemma cover_Y {x} (hx : x ∈ f.yachtU.zeroSet) : ∃ i, x ∉ (f.edgeV i).zeroSet := by
  change x ∈ ((boundary f.w _).pull f.yachtProj).zeroSet at hx
  rw [QC.Sec.zeroSet_pull, QC.Sec.zeroSet_eq] at hx
  obtain ⟨i, h⟩ := (cover_edge f.w (sails S) (ptMap f.yachtProj x)).resolve_left hx
  use i
  change x ∉ ((edgeLine f.w _ i).pull f.yachtProj).zeroSet
  rw [QC.Sec.zeroSet_pull, QC.Sec.zeroSet_eq]
  exact fun h' => h' h

lemma exists_tack (h : Helm f) :
    ∃ j : f.Jib, j.V = f.edgeV ∧ j.delta = h.delta ∧
      ∀ i, Set.range (ptMap h.shore) ⊆ (j.v i).zeroSetᶜ := by
  choose v vp vc vn using reeve_section f _ _ h.map_inlet
  refine ⟨⟨f.edgeV, v, h.delta, cover_Y f, vp, ?_⟩, rfl, rfl, ?_⟩
  · intro A x j i
    refine Eq.trans ?_ (vc j x i)
    rw [← h.delta_flat, comp_app h.delta, Ground.meadowFlat_app]
  · rintro i _ ⟨z, rfl⟩
    apply vn
    rw [Set.mem_preimage, ← ptMap_comp, h.shore_map, ptMap_comp]
    exact ⟨_, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift
