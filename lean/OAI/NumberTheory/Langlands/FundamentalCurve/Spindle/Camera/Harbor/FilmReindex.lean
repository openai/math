module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmIso
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RayRoute
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumReindex
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotStage

/-!
# Column and word reindexing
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
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

variable {v : Tree} {c d : Col}

lemma swap (r : c.pos ≃ d.pos) (t : Angle M U w)
    {K} (hk : p.reg w c K) :
    p.reg w d ((Col.swap r _).sub K) ∧
    ∀ A, (p.film t d).deg ((Col.swap r _).sub K) A = (p.film t c).deg K A := by
  refine p.iso _ _ ((p.pivot.word w).map_swap r)
    (fun i K => ((a.spool_good w i).swap r).reg K)
    t t id ?_ (fun _ x => x) hk
  intro i K h A
  have k := ((a.spool_good w i).swap r).cash (a.good w c i) (a.good w d i) h
  exact congrArg (fun g => M.eval g (a.aim t.beam A i)) k

lemma reindex (r : w.pos ≃ v.pos) (t : Angle M U v)
    {K} (hk : p.reg w c K) :
    p.reg v c ((c.iso (Tree.reindex r _)).sub K) ∧
    ∀ A, (p.film t c).deg ((c.iso (Tree.reindex r _)).sub K) A =
      (p.film (t.sub r) c).deg K (Studio.along r A) := by
  refine p.iso (fun i => c.iso (Tree.reindex r _)) _ ?_
    (fun i K => ((a.base_good i).reindex r c).reg K)
    (t.sub r) t (Studio.along r) ?_ (fun _ z => cutback_pos _ z) hk
  · have e := (p.pivot.word w).map_col_map (p.pivot.word v) c
      (fun i => (Tree.reindex r (a.Y i)).hom)
    rw [p.pivot.map_reindex] at e
    exact e
  intro i K h A
  let f : a.slot w i ≃ a.slot v i := keysRoute (a.row i).s r
  have ch : (a.drum v c i).cash ((c.iso (Tree.reindex r _)).sub K) =
      ((a.drum w c i).cash K).submatrix f.symm f.symm :=
    ((a.base_good i).reindex r c).cash (a.good ..) (a.good ..) h
  rw [price,price,a.aim_sub t (w := w) r i f (route_keys _ _) A,ch,← M.eval_reindex _ _ f]
  simp

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
