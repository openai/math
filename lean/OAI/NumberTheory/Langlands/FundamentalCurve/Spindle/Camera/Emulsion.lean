module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Matinee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumMask
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumReindex
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotStage

/-!
# Reading cells through the pivot
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera
variable (a : Camera U Λ H)


abbrev mask (w) (c) (s : Set (LeafBox Λ w)) : a.cord w c :=
  fun i => (a.drum w c i).mask (a.label w i ⁻¹' s)

lemma array_mask (w c s) :
    a.array (fun i => a.screenSet w c i s) = a.mask w c s := by
  funext i
  have e : a.screenSet w c i s = (a.dial w c i).read (a.mask w c s i) := by
    funext j
    rw [mask,Drum.read_mask]
    rfl
  rw [array,e]
  exact (a.dial w c i).forth ((a.drum w c i).stable_mask _)

namespace Harbor
variable {a} {Z : D} (p : a.Harbor Z)

abbrev pane (w c s) := p.q (a.mask w c s)

lemma pane_cell (w ℓ) :
    p.pane w .one {z | z.1 = ℓ} = p.exhibit.cell w ℓ := rfl

lemma pane_prod (w) (c k : Col) (s) :
    p.pane w (c.plus k) s = (p.pane w c s).prod (p.pane w k s) :=
  (congrArg p.q (funext fun i => (a.spool w i).mask_prod c k _)).trans
    ((p.pivotAt w c).cut_prod (p.pivotAt w k) (a.mask w c s) (a.mask w k s))

lemma pane_cyl [LengthComplete D] [TensorRightExact D] (v c s) :
    p.pane (w.pair v) c (LeafBox.sub Sum.inl ⁻¹' s) = Studio.cyl v (p.pane w c s) := by
  refine Eq.trans (congrArg p.q (funext ?_)) (p.pivot.cut_cyl v c (a.mask w c s))
  intro i
  exact Drum.mask_cyl _ _ c (a.spool_good w i) (a.spool_good v i) _ _ fun _ _ => Iff.rfl

lemma pane_route {v : Tree} (f : w.pos ≃ v.pos) (c s) :
    p.pane v c (LeafBox.sub f ⁻¹' s) = (c.iso (Tree.reindex f _)).hom.push (p.pane w c s) := by
  have e : (p.pivotAt w c).map (p.pivotAt v c) (fun i =>
      (c.iso (Tree.reindex f _)).hom) = (c.iso (Tree.reindex f _)).hom := by
    have r := (p.pivot.word w).map_col_map (p.pivot.word v) c
      (fun i => (Tree.reindex f (a.Y i)).hom)
    rw [p.pivot.map_reindex] at r
    exact r
  change _ = Mor.push _ ((p.pivotAt w c).cut _)
  rw [← e,← Pivot.cut_push]
  refine congrArg p.q (funext fun i => Drum.match_mask _ _ ((a.base_good i).reindex f c) _ _ ?_)
  intro j
  suffices LeafBox.sub f (a.label v i (Tree.route f j)) = a.label w i j from
    show LeafBox.sub f _ ∈ s ↔ _ from by rw [this]; rfl
  apply Prod.ext <;> funext l <;>
    simp [LeafBox.sub,label,Negative.key,Tree.axis_route]

end Harbor

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
