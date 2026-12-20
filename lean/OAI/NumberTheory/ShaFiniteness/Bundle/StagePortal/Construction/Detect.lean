module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction.Lift

/-!
# Detecting positive gaps

The converse to `cut_le`: a containment on points must come from
an almost containment. A generic point on a family is represented
above a root node (modeling that family) by the universal projection
from refinements to the root, which is always almost epic.
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

variable (F : Forest s C) {X Y Z : ObFam C}

def Epic (f : X.Arrow Y) : Prop := s.Reads (fun i => gap ⊤ (f i).range) 0

theorem epic_comp {f : X.Arrow Y} {g : Y.Arrow Z}
    (hf : Epic (s := s) f) (hg : Epic (s := s) g) :
    Epic (s := s) (fun i => (g i).comp (f i)) := by
  unfold Epic at *
  have h := hg.add hf; rw [add_zero] at h
  refine null_mono h (fun i => gap_nonneg ..) fun i => ?_
  refine (gap_triangle _ (g i).range _).trans (add_le_add le_rfl ?_)
  rw [← Hom.map_top, ← Hom.map_top, Hom.gap_map, Hom.comp_map]
  exact gap_anti_right _ ((g i).gc.le_u_l _)

theorem generic_proj (X : ObFam C) :
    ∃ (a : F.Node) (p : ∀ b : F.Node, (F.S b.j).Arrow X),
      (∀ b ≥ a, Epic (s := s) (p b)) ∧
      ∀ b k (e : F.Edge b.j k), p (b.child e) = fun i => (p b i).comp (e.f i) := by
  classical
  obtain ⟨j,⟨g⟩⟩ := F.cover X
  let base : ∀ j, (F.S j).Arrow X :=
    Function.update (fun _ _ => 0) j (fun i => (g i).hom)
  obtain ⟨p,hp,h⟩ := F.section_rec (fun b => (F.S b.j).Arrow X) base
    (fun _ _ e f i => (f i).comp (e.f i))
  refine ⟨⟨j, .root j⟩, p, Node.induction ?_ ?_, h⟩
  · have hb : base j = _ := Function.update_self ..
    rw [hp, hb]
    refine s.reads_zero.congr fun i => ?_
    rw [Hom.range_eq_top.mpr (g i).surjective, gap_self]
  · intro b _ ih k e
    rw [h]
    exact epic_comp e.epic ih

theorem null_of_top (V : X.Cuts) (h : F.cut V = ⊤) :
    s.Reads (fun i => gap ⊤ (V i)) 0 := by
  classical
  obtain ⟨a,p,hp,hc⟩ := F.generic_proj X
  let x : F.Repr X := ⟨fun t => if t = 0 then fun b i => p b i else 0, by
    intro t
    dsimp only
    split
    · rename_i ht; subst t
      exact Eventually.of_forall fun b =>
        ⟨F.semi_arrow (p b), fun k e i w => by dsimp; rw [hc]; rfl⟩
    · exact Eventually.of_forall fun _ => ⟨F.semi_zero _ _ _, fun _ _ _ _ => rfl⟩⟩
  have hx : F.classOf x ∈ F.cut V := h.symm ▸ trivial
  obtain ⟨b,hb,k⟩ := F.eventually.mp (F.mem_cut.mp hx 0) a
  have e i : (p b i).range ≤ V i :=
    Hom.map_le.mpr fun w _ => by simpa [x] using k b le_rfl i w
  exact null_mono (hp b hb) (fun i => gap_nonneg ..) (fun i => gap_anti_right _ (e i))

theorem cut_le_iff (U V : X.Cuts) :
    F.cut U ≤ F.cut V ↔ s.Reads (fun i => gap (U i) (V i)) 0 := by
  refine ⟨fun h => ?_, F.cut_le⟩
  let A : ObFam C := fun i => (U i).sub
  let f : A.Arrow X := fun i => (U i).incl
  have hw : F.cut (fun i => (f i).comap (V i)) = ⊤ := by
    rw [cut_comap, ← top_le_iff, ← F.cut_top A, ← AddSubgroup.map_le_iff_le_comap,
      ← cut_map]
    simpa [f] using h
  exact (F.null_of_top _ hw).congr fun i => by rw [← Hom.gap_map]; simp [f]

end Forest
end OAI.NumberTheory.ShaFiniteness.StagePortal
