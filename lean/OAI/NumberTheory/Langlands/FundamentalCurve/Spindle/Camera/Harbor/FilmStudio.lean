module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmTilt
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmMoney
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.FilmSide
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmReindex
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmTie
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotStage

/-!
# Post-production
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

def studio : Studio M Z where
  reg := p.reg
  d _ c s := p.film (still U s) c

lemma diagonal (w : Tree) (c : Col) :
    p.studio.Value (w := w) (c := c.plus c) (aid _).graph (fun _ _ => 0) := by
  let x : a.cord w (c.plus c) := fun _ => (aid _).graph
  obtain ⟨r,h⟩ := p.black (x := x) (fun i => ((a.spool_good w i).diag c).1)
    (fun i => ((a.spool_good w i).diag c).2)
  rw [← (show p.q x = (aid _).graph from (p.pivotAt w c).diag)]
  exact ⟨r.reg,fun s A => DFunLike.congr_fun (h (still U s)) A⟩

lemma finished [TensorRightExact D] : p.studio.Valid where
  size := by
    have h := p.rank (w := .leaf) (c := .one) ⊤
    rw [p.q_top] at h
    refine ((len D).sb_top _).symm.trans (tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => ?_))
    exact (((len C).sb_top _).trans (a.width .leaf i)).symm
  common _ _ _ := p.common ..
  closed _ _ _ := (p.all ..).closed
  ax _ _ _ := by
    rw [show Studio.β M = M.kappa by funext i; fin_cases i <;> rfl]
    exact p.ax ..
  top _ _ _ := p.top ..
  nonpos _ _ _ _ h _ hh := p.nonpos _ h hh
  only _ _ _ _ h := p.only _ h
  money _ _ _ h := p.money h
  prod h k := ⟨(p.price_prod h k).1,fun s => (p.price_prod h k).2 (still U s)⟩
  factors _ _ h := ⟨(p.price_factors h).1,(p.price_factors h).2.1⟩
  diagonal := p.diagonal
  swap e h := ⟨(p.swap e (still U 1) h).1,fun s => (p.swap e (still U s) h).2⟩
  reindex e h := ⟨(p.reindex e (still U 1) h).1,fun s => (p.reindex e (still U s) h).2⟩
  cylinder v _ _ h := ⟨p.cyl_reg v h,fun s => p.cylinder (still U s) h⟩
  spectator _ _ _ _ h k hk s _ hY l z u g := p.spectator (still U s) hY l h k hk z u g

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
