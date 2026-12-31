module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Functor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Positive
public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Tone
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Good
public import OAI.NumberTheory.Langlands.WeightMonodromy.PeriodBounds
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.WDTate

/-!
# Proof of exact comparison

Compare across primes even at a coefficient prime, using one-sided reconstruction
and the ranks test in the period export (`PeriodBounds`). Via reduction to simples;
no odd/even or equal-valuation special cases needed. As in `ComparisonTheorem` A, for the
effective simples we use the good-prime integral bound.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable [GlobalWeightMonodromy] [GoodPrimeConsequences]

variable [PeriodBounds] [LabelTheorem] [WeightTheorem] [RankReconstruction]

private lemma coeff_pos (gx : X.Geometric) (gy : Y.Geometric)
    (sx : X.Simple) (sy : Y.Simple) (px : X.Effective) (py : Y.Effective)
    (t : X.SameTrace ι Y ι') (v : FinPlace F) (vx : v.p.val = p) :
    SameWD ι ι' (X.wd v) (Y.wd v) := by
  obtain ⟨E, α, b⟩ := GoodPrimeConsequences.integralBound gx px ι
  obtain ⟨hd, w, wx, wy⟩ := chord ⟨gx.1, gx.2, sx.semisimple⟩ sx b
    ⟨gy.1, gy.2, sy.semisimple⟩ t
  exact RankReconstruction.compare (pure_of_goodWeight gx _ wx v)
    (pure_of_goodWeight gy _ wy v)
    (by rw [gx.wd_dim, gy.wd_dim, hd])
    (PeriodBounds.ranks gx sx px gy sy py b t hd v vx)

variable [GeoAPI]

private lemma coeff (gx : X.Geometric) (sx : X.Semisimple) (gy : Y.Geometric) (sy : Y.Semisimple)
    (t : X.SameTrace ι Y ι') (v : FinPlace F) (vx : v.p.val = p) :
    SameWD ι ι' (X.wd v) (Y.wd v) := by
  let := arithmetic
  refine lift_cases (arena v) (arena v) ?_ ⟨gx, gx.1, gx.2, sx⟩ ⟨gy, gy.1, gy.2, sy⟩
    (GeometricArithmetic.arithmetic gx sx ι) t
  rintro A B ⟨ga, -⟩ ⟨gb, -⟩ sa sb E β _ _ t
  obtain ⟨d, pa, pb⟩ := ((positive ga).and (positive gb)).exists
  have h := coeff_pos (ga.tate d) (gb.tate d) (sa.twist _) (sb.twist _) pa pb (t.tate d) v vx
  simpa using (h.congr (ga.wd_tate d v) (gb.wd_tate d v)).tate (-d)

variable [AwayComparison]

private lemma compare_all (gx : X.Geometric) (sx : X.Semisimple)
    (gy : Y.Geometric) (sy : Y.Semisimple)
    (t : X.SameTrace ι Y ι') (v : FinPlace F) :
    SameWD ι ι' (X.wd v) (Y.wd v) := by
  by_cases vx : v.p.val = p
  · exact coeff gx sx gy sy t v vx
  by_cases vy : v.p.val = p'
  · exact (coeff gy sy gx sx t.symm v vy).symm
  let := arithmetic
  exact AwayComparison.compare ⟨gx.1, gx.2, sx⟩ ⟨gy.1, gy.2, sy⟩
    (GeometricArithmetic.arithmetic gx sx _) t v vx vy

theorem exact_proof : ExactComparison where
  compare := compare_all
  rational x s f v := f.rationalWD (fun _ t => compare_all x s x s t v)

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
