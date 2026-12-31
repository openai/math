module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Trophy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Charged
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

/-!
# Positive perturbations on a cultivated farm
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

variable [AmpleAPI] [GD.TileAPI R.k]
  {M : Farm O} {N : Farm P} {Z : Space R.k} {f : N.space ⟶ Z}
  {X : Space R.k} {H : GD X} {i : X ⟶ Z} {g : N.special.space ⟶ X}

lemma tend (n : N.Climate) {L : ELine N.gd} (ha : RelAmple f L.val)
    (hb : H.TileBase) (tiles : H.Tiled) (closed : ClosedImm i)
    (a : GD.Map N.special.gd H g) (cart : a.Cart) (sq : g ≫ i = N.spIncl ≫ f)
    (d) (e : -N.cl d = EPicR.cls (L.pull N.gdSp)) :
    N.special.gd.Tiled ∧ ∀ w ∈ H.positive, ∃ ε : ℝ, 0 < ε ∧
      EPicR.pull a w - ε • N.cl d ∈ N.special.gd.positive := by
  let L' := L.pull N.gdSp
  have hs : RelAmple g L'.val := by
    refine RelAmple.of_comp ?_ closed.affine.quasiAffine.separated
    rw [sq]
    exact ha.pull n.closed.affine.quasiAffine
  have ht := GD.TileAmple.of_relAmple hs hb.obj n.sp H
  refine ⟨tiles.transfer hb a cart n.sp L' ht, ?_⟩
  intro w hw
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop 0).and (tiles.perturb hb a cart n.sp L' ht hw)).exists
  have := N.special.gd.positive.smul_mem (inv_pos.mpr hb) h
  refine ⟨_, inv_pos.mpr hb, ?_⟩
  rw [sub_eq_add_neg, ← smul_neg, e, add_comm]
  rwa [smul_add, inv_smul_smul₀ hb.ne'] at this

variable [ChartedAPI R.k]

lemma cultivate [ClimateAPI S] (n : N.Climate)
    (v : ∃ L : VLine N.job.param, RelAmple f L.line.val)
    (hx : Charted X) (air : H.Airy) (tiles : H.Tiled) (closed : ClosedImm i)
    (a : GD.Map N.special.gd H g) (cart : a.Cart) (sq : g ≫ i = N.spIncl ≫ f) :
    N.special.gd.Tiled ∧ ∀ w ∈ H.positive, N.Charged (EPicR.pull a w) := by
  obtain ⟨L, h⟩ := v
  obtain ⟨V, e, -⟩ := n.vertical L
  rw [← e] at h
  let d := -(RealCoeff.of V.div)
  have hcl : -N.cl d = EPicR.cls (V.line.pull N.gdSp) := by
    unfold d
    rw [map_neg, neg_neg, ← EPicR.pull_cls]
    rw [Farm.cl, LinearMap.comp_apply, VDivR.cls_of]
    rfl
  obtain ⟨tiled, pos⟩ := tend n h (GD.tileBase hx (air.arr hx).1) tiles closed a cart sq d hcl
  refine ⟨tiled, fun w hw => ?_⟩
  obtain ⟨ε, -, hp⟩ := pos w hw
  exact ⟨ε • d, by rwa [map_smul]⟩

lemma Prize.virtue {q : N.Map M} {I D} (d : Prize q I D)
    (m : M.Climate) (n : N.Climate) {b} (h : M.Day b) :
    q.transplant.Virtue d.fee :=
  (tend n (L := D.L) d.ample (GD.tileBase m.sp (h.airy.arr m.sp).1)
    h.tiled m.closed _ d.cart q.comm d.fee d.cl).2

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
