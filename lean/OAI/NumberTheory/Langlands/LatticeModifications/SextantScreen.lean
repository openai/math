module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Spindle

/-!
# The screen and its strictly-lowering subbundle on tiles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace lat

abbrev screen (d e : X ⟶ lat p k n) :=
  QC.homObj ⟨film d,(film_rank d).isBundle⟩ (film e)

end lat

namespace Polygon

variable (p k) in
abbrev spyglass (b : Polygon w) : QC (chain p k w) :=
  lat.screen (b.wake p k) (b.orbit p k 0)

end Polygon

namespace Mosaic

variable [Finite E] [Grass.API] (a : Mosaic w) (b : a.Block)

variable (p k) in
abbrev reeds := (QC.pull (a.thread p k)).obj (a.tasselLower _ b)

omit [Finite E] [Grass.API] in
private def Whist [PerfectRing A p] {d e : a.tile p k ⟶ lat p k n}
    (x : a.tile p k A) (t : (lat.screen d e).obj x) : Prop :=
  ∀ (i : b.val.Edge) v, v.val ∈ (b.val.arcLat x.val i.castSucc).sub →
    ∃ u, QC.happ t (lat.residue (lat.pt_lattice (d.app x)) v) =
      lat.residue (lat.pt_lattice (e.app x)) u ∧ u.val ∈ (b.val.arcLat x.val i.succ).sub

private lemma reeds_image {d e : a.tile p k ⟶ lat p k n}
    (hd : a.spoolTip p k b = d) (he : a.spoolTip p k b = e) :
    ∃ g : a.reeds p k b ⟶ lat.screen d e,
      (∀ (A : CommAlgCat.{0} k) (x : a.tile p k A), LeftSplit (g.appL x)) ∧
      (∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : a.tile p k A) t,
        a.Whist b x t ↔ ∃ r, g.app x r = t) := by
  subst d e
  refine ⟨(QC.pull (a.spindle p k b)).map (FlagB.lowerIncl ..),
    fun _ x => FlagB.leftSplit_lowerIncl _ _ ((a.spindle p k b).app x),?_⟩
  intro A _ x t
  have sur := lat.residue_surj (lat.pt_lattice ((a.spoolTip p k b).app x))
  constructor
  · intro h
    refine ⟨⟨t,(((a.spindle p k b).app x).2.mem_lower).mpr ?_⟩,rfl⟩
    intro i v hv
    obtain ⟨w,rfl⟩ := sur v
    obtain ⟨u,eq,hu⟩ := h i w ((a.spindle_track b x _ w).mpr hv)
    exact Set.mem_of_eq_of_mem eq ((a.spindle_track b x _ u).mp hu)
  · rintro ⟨t,rfl⟩ i v hv
    have hm := (((a.spindle p k b).app x).2.mem_lower).mp t.2 i _
      ((a.spindle_track b x _ v).mp hv)
    obtain ⟨u,eq⟩ := sur _
    exact ⟨u,eq.symm,(a.spindle_track b x _ u).mpr (eq.symm ▸ hm)⟩

variable (p k)

lemma spyglass_image :
    ∃ g : a.reeds p k b ⟶ (QC.pull (a.tileChain p k)).obj (b.val.spyglass p k),
      (∀ (A : CommAlgCat.{0} k) (x : a.tile p k A), LeftSplit (g.appL x)) ∧
      (∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : a.tile p k A)
          (t : (b.val.spyglass p k).obj x.val),
        b.val.Lay x.val (QC.happ t) ↔ ∃ r, g.app x r = t) :=
  reeds_image a b (a.spoolTip_wake p k b) (a.spoolTip_orbit p k b)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
