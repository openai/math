module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Sync
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Dense

/-!
# Specialization of integral maps
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] {A B C D E : W.Bundle}

variable {f : A.obj ⟶ₒ B.obj} {g : ∀ v, A.loc v ⟶ₜ B.loc v}
include R


variable {R}

private theorem dense (h : R.Wire A B f g) (X)
    (hi : X ⊓ f.ker = ⊥) (hm : f.map X = ⊤)
    (hd : B.deg ⊤ ≤ A.deg X) (v d) (y) (hy : y ∈ B.base v) :
    ∃ x ∈ A.base v, x ∈ A.red v X ∧ g v x - y ∈ (B.base v).down d := by
  have r := h.rebate X ⊥ {v} (fun _ => d)
  rw [Finset.sum_singleton, R.deg_bot, add_zero, Obj.Hom.comap_bot, hi,
    R.deg_bot, zero_add, hm, sup_bot_eq] at r
  let D := A.defect B.face f (h.sends v) X ⊥ d
  have e : wt v * D ≤ 0 := by
    apply WithBot.coe_le_coe.mp
    apply (WithBot.add_le_add_iff_left (R.good_top B)).mp
    rw [WithBot.coe_zero,add_zero]
    exact (add_le_add hd le_rfl).trans r
  replace e : D ≤ 0 := nonpos_of_mul_nonpos_right e (W.pos v)
  have t : B.trace v d ⊤ = ⊤ := by simp [Contour.trace, R.red_top]
  have b : B.trace v d ⊥ = ⊥ := by simp [Contour.trace, R.red_bot]
  dsimp only [D, Contour.defect] at e
  rw [hm,sup_bot_eq,t,b,sup_bot_eq,sub_nonpos] at e
  have m := eq_of_len_eq le_top (le_antisymm (len_mono le_top) e)
  obtain ⟨z,hz,ez⟩ := Obj.Hom.mem_map.mp
    (m.ge (Cut.mem_top (x := (B.base v).cls _ ⟨y,hy⟩)))
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hz
  rw [Contour.barMap, Tower.Hom.win_cls, Lat.cls_eq_cls] at ez
  exact ⟨x,x.property,hx,ez⟩

variable (R)

/-- Rebate at the source projection gives surjectivity on all windows.
Lift a right inverse for the projection of the reduced graph and
compose with its target projection. -/
theorem specialize (h : A.Integral B f) (v) :
    A.Spec B f v (A.hot B f v) := by
  let G := (A.prod B).red v f.graph
  let L := G.subLat ((A.prod B).base v)
  let p := ((A.loc v).fst (B.loc v)).comp G.incl
  have hp : p.Sends L (A.base v) := fun _ hx => hx.1
  have hr : G.sub.rank = (A.loc v).rank := by
    change ((A.prod B).red v f.graph).rank = _
    rw [R.rank_red, Obj.Hom.len_graph, R.rank_loc]
  have hm : (A.obj.fst B.obj).map f.graph = ⊤ := by
    rw [← f.graphOn_top, Obj.Hom.fst_map_graphOn]
  have hi : f.graph ⊓ (A.obj.fst B.obj).ker = ⊥ := by
    -- rank
    have r := (A.obj.fst B.obj).rank f.graph
    rw [hm, len_top, Obj.Hom.len_graph, add_eq_left] at r
    exact (eq_of_len_eq bot_le (by rw [r,Cut.len_bot])).symm
  rw [Bundle.Integral, Bundle.Fee, WithBot.coe_zero, add_zero] at h
  have onto : p.Onto L (A.base v) := hp.onto (by
    intro y hy
    obtain ⟨x,hx,hxG,e⟩ := dense (R.fst A B) _ hi hm h v 1 y hy
    refine ⟨⟨x,hxG⟩,hx,?_⟩
    rw [← neg_sub]
    exact Lat.neg_mem _ e)
  obtain ⟨j,hj,_⟩ := onto.iso hr
  let i := j.inv
  have he x : p (i x) = x := by rw [← hj]; exact j.right x
  have hs : i.Sends (A.base v) L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := onto.lift y hy
    rw [← hj, show i (j.hom x) = x from j.left x]
    exact hx
  let g := ((A.loc v).snd (B.loc v)).comp (G.incl.comp i)
  have hg : A.Spec B f v g := by
    refine ⟨R.sync_of_all ?_, fun _ hx => (hs hx).2⟩
    intro x
    rw [show (x,g x) = (i x).val from Prod.ext (he x).symm rfl]
    exact (i x).property
  rwa [hg.hot]

end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness
