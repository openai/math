module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrameOverlap
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public import OAI.NumberTheory.Langlands.AG.SmoothModel
import OAI.NumberTheory.Langlands.AG.ProjB.ProjCell
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
import OAI.NumberTheory.Langlands.AG.Op.RightFactor
import OAI.NumberTheory.Langlands.LatticeModifications.View.ViewWindow
import OAI.NumberTheory.Langlands.AG.PB.Upgrade
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.GoodBoundsClosure

/-! # Frame overlap certificate and smooth models -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Finite E]

theorem view_transparent (D : View p k n E) : D.Transparent := by
  have := chowField k p
  have := AG.Concrete.ratBound p k
  intro N hi t h
  exact D.ray_window hi (PB.cell_homotopy k D.cell).bhomotopy h

open _root_.CategoryTheory Space Step chain

theorem smoothChain {X Y : Space k} {f : X ⟶ Y} {d : ℕ}
    {w : List (Step n E)} {y : Y ⟶ latSpace p k n E} {x : X ⟶ chain p k w}
    (h : SmoothModel p Y d) (S : IsPullback x f (chain.src p k w) y) :
    SmoothModel p X (d + wordDim w) := by
  have := chowField k p
  have := Grass.api
  induction w generalizing Y d with
  | nil => exact ((BSmooth.iso _).base S).smoothModel h
  | cons s w ih =>
    rw [wordDim_cons, ← add_assoc]
    obtain ⟨M,_,_,P⟩ := obtain_pb (src p k [s]) y
    obtain ⟨_,T,-⟩ := split_pb (g := left p k [s] w) S P
    refine ih ?_ (T.paste_horiz (isPullback ..).flip)
    have := h.good
    have : Zariski M := ((ChowModelAPI.good_iff p _).mp ((canonical_step_proper ..).rep P)).1
    rw [← panel_π] at P
    have g := grass_smooth (latSpace.hasRank_red p k n s.factor) s.grRank
    obtain ⟨U,_,_,R⟩ := obtain_pb (Grass.π (latSpace.red p k n s.factor) s.grRank) y
    obtain ⟨_,Q,-⟩ := split_pb P R
    have m := (g.base R).smoothModel h
    have : Zariski U := m.1
    rw [← s.dim_gr]
    exact ((panel_pe p k s).base Q).smoothModel_iff.mpr m

omit [Finite E] in
theorem smoothJ (D : View p k n E) : Smooth (toPt D.J) ∧ PureDim D.J (D.d + D.j) := by
  have := chowField k p
  have h := (QPFlatAPI.smooth_pt D.r.B D.d).mpr ⟨inferInstance,D.smooth,D.pure⟩
  have t : BSmooth (toPt D.J) (D.d + D.j) := by
    rw [add_comm]
    exact D.cell.bsmooth.comp h
  exact ((QPFlatAPI.smooth_pt ..).mp t).2

omit [Finite E] in
theorem dualityJ (D : View p k n E) :
    ∃ (_ : Good (pt k)) (_ : Good D.J) (_ : Good D.S) (x : CH D.S),
      PerfectEquiv p (perfection.proj p D.J) ∧ BEquiv (perfection.proj p D.J) ∧
      push (perfection.proj p D.J) x = fundamental D.J ∧ Duality x D.m := by
  have := chowField k p
  have := D.qp
  have h := (QPFlatAPI.smooth_pt D.J (D.d + D.j)).mpr ⟨inferInstance,smoothJ D⟩
  have : Good D.J := by infer_instance
  let pe := PerfectEquiv.proj p D.J
  have : Good D.S := pe.bequiv.proper.rep.source
  refine ⟨inferInstance, inferInstance, inferInstance, _, pe, pe.bequiv, pe.bequiv.push_op (.id_horiz _) _, ?_⟩
  simpa [View.m, Op.eval] using h.duality.strong pe.homotopy.toStrong

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
