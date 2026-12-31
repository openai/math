module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Strand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Parameter specialization on the plain layer, in eval form
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke

open AG Space

variable {R : Roster} (S : Shape R) (l : ℕ)
local notation "O" => Layer.plain S l

/-- Parameter section. -/
abbrev plainClock : (QC.unit (O).space).Sec :=
  (clockSec R).pull (O).t

section

variable [Bay R] [ChartedAPI R.k]

lemma plain_perfect [NeZero l] : PerfectQP (O).space := Bay.strand S l

lemma model_plain {T : Trait S} [NeZero l] {M : Model O T} (h : M.Valid) :
    PerfectQP M.space ∧ PerfectQP M.special.space := by
  have hb := plain_perfect S l
  have hs : PerfectQP (O).sp :=
    (PerfectQP.pt R.p).pullback hb Bay.line.charted (fibre_pb O)
  exact ⟨h.proper.rep (.id_horiz _) hb, h.proper.rep (pb.isPullback ..) hs⟩

private lemma closed : ClosedImm R.origin := by
  have := (Bay.line (R := R)).qcSepScheme
  exact .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated

lemma closed_origin : ClosedImm (origin S l) :=
  ChartedAPI.closed_base closed (origin_pb S l)

variable [ChowBM R.k] [CarrierAPI R.k]

private lemma carrier : Carries R.origin (clockSec R).zeroSet := by
  have e : (clockSec R).zeroSet = Set.range (ptMap R.origin) := R.range_origin.symm
  exact e ▸ CarrierAPI.carries closed

variable [Biv (Space R.k)]

lemma carries_origin : Carries (origin S l) (plainClock S l).zeroSet := by
  change Carries _ ((clockSec R).pull (O).t).zeroSet
  rw [QC.Sec.zeroSet_pull]
  exact carrier.base (origin_pb S l)

lemma model_origin {T : Trait S} [NeZero l] {M : Model O T} (h : M.Valid) :
    ClosedImm M.spIncl ∧ PQPProper M.spIncl ∧ Carries M.spIncl M.param.sec.zeroSet := by
  have s : IsPullback (toPt _) M.spIncl R.origin (M.map ≫ (O).t) :=
    (pb.isPullback M.map (O).spIncl).flip.paste_horiz (fibre_pb O)
  have hc := ChartedAPI.closed_base closed s
  refine ⟨hc, .of_closedImm (model_plain S l h).2.charted h.charted hc, ?_⟩
  change Carries _ ((clockSec R).pull (M.map ≫ (O).t)).zeroSet
  rw [QC.Sec.zeroSet_pull]
  exact carrier.base s

end

variable [NeZero l]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [Sound R] [Gauge R]

variable [ChartDimAPI R.k] [ECyAPI R.k] [ChowPointAPI R.k]
variable [CycleAPI R.k] [CarrierAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k]

lemma plain_tick [Good (O).space] :
    (eulerAt (plainClock S l) (origin S l)).eval (ECy.eval (𝟙 _) (O).streamWater) =
      (S.atlasOp l).eval (ptClass _) := by
  have : NeZero (O).level := ‹NeZero l›
  have e : (O).streamWater = strandWater O :=
    stream_def.trans (ECy.pull_id _)
  have h : ((tick R).base (origin_pb S l)).HasDegree
      ((O).fdim S.dim + 1 - (S.overhead l + S.dim)) := by
    change Op.HasDegree _ (S.overhead l + S.dim + 1 - _)
    rw [add_sub_cancel_left]
    exact Gauge.tick_degree.base _
  have b : (tick R).base (origin_pb S l) = eulerAt (plainClock S l) (origin S l) :=
    eulerAt_base (QC.unit_isLine _) _ carrier Set.Subset.rfl _
  have hx := Bay.strand S l
  have hy := Bay.raw S l
  rw [← b,e]
  have := hx.good
  exact (ECy.eval_cap hx.charted hy.charted (hy.rep hx.charted _)
    (Sound.raw_dim ..) h hx.chart (.id_horiz _) (strandWater O)).symm.trans
    ((congrArg (ECy.eval (𝟙 _)) (strand_tick O)).trans (eval_water hy (Gauge.raw ..)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke
