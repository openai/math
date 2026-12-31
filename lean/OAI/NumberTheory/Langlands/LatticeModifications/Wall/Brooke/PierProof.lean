module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Buoy
import OAI.NumberTheory.Langlands.AG.ECy.Top

/-!
# Pier geometry
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [Sound R] [ChartDimAPI R.k]
variable [Gauge R]
variable [ECyAPI R.k] [ChowPointAPI R.k]
variable {P : Payload R.k}

variable {l : ℕ} [NeZero l] {Y : P.Pier S l}

lemma pier_water (hp : P.Valid) (h : Y.Valid) :
    Y.water = load P h.rect _ (rawWater S l) := by
  have hx := Bay.raw S l
  rw [Y.water_def h.rect]
  exact box_water hx (rect_perfect h.rect hx hp.pqp) h.rect (Gauge.raw S l) hp.degree
    (load_dim hp h.rect hx.charted (Sound.raw_dim ..) (root_d ..)) (root_d ..)

variable [Tide R]

lemma pier_facts (h : Y.Valid) (hp : P.Valid) : Y.Facts := by
  have hx := Bay.raw S l
  have hy := rect_perfect h.rect hx hp.pqp
  have dy := load_dim hp h.rect hx.charted (Sound.raw_dim ..) (root_d ..)
  have ee : ECy.eval (𝟙 _) Y.water = (boxOp h.rect (S.atlasOp l) P.op).eval (ptClass _) := by
    rw [Y.water_def h.rect]
    exact eval_water hy (box_degree h.rect (Gauge.raw ..) hp.degree (root_d ..))
  refine ⟨hy, load_proper hp h.rect, dy, ?_, fun _ => ee⟩
  refine ECy.Effective.of_eval hy.charted dy hy.chart ?_ ?_
  · exact fun x _ => ⟨x,by simp⟩
  · rw [ee]
    exact Tide.raw S l hp h.rect

open Payload

omit [Gauge R] [ECyAPI R.k] [ChowPointAPI R.k] in
lemma bare_valid : (bare R.k).Valid where
  pqp := PerfectQP.pt R.p
  proper := show PQPProper (𝟙 (pt R.k)) from .of_isIso _
  dim := Sound.point
  degree := Op.unit_degree _
  effective x hx := by
    change 0 ≤ topCoeff _ x ((Op.unit _).eval (ptClass R.k))
    rw [Op.unit_eval]
    exact Tide.point x hx

theorem pierAPI : PierAPI R where
  facts := pier_facts
  bare_valid := bare_valid
  eval_here S l _ := by
    have h := bare.valid_here S l
    have r : Rect (𝟙 (S.atlas l)) (toPt _) := h.rect
    let := (Bay.raw S l).good
    have e : boxOp r (S.atlasOp l) (Op.unit _) = S.atlasOp l := by
      refine (congrArg (fun α => (S.atlasOp l).chain α)
        (Op.unit_base (toPt (S.atlas l)))).trans ?_
      exact Op.thenAs_unit _ (.of_good _)
    exact ((pier_facts h bare_valid).eval h.rect).trans
      (congrArg (fun α => α.eval (ptClass R.k)) e)

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
