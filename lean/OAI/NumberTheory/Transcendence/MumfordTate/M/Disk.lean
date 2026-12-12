module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Specialize
public import OAI.NumberTheory.Transcendence.Geo.Ncf.GM
public import OAI.NumberTheory.Transcendence.Geo.Katz.DiskSpec

/-!
# Connection and disk solutions on measuring charts
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
open LogFam LogSch

attribute [local irreducible] DR DMap.hcell katz

variable (S : Stage)

theorem freeBC [NcfFacts] (c : S.Chart) : S.FreeBC c :=
  (S.C.ncf_chart c).uniform c.sep S.markCell

abbrev Frame (c : S.Chart) (I : Type) :=
  Module.Basis I ℚ[X] (S.Bundle c)

variable {c : S.Chart} {I : Type}

def matrix (b : S.Frame c I) : Matrix I I ℚ[X] :=
  Katz.matrix b
    (katz (S.C.chartLog c) (polyProjection c.d) (polyForm c.d) S.markCell S.r)

lemma residue [NcfFacts] [Fintype I] [DecidableEq I]
    (b : S.Frame c I) (z : ℂ) (hz : evaluate z c.d = 0)
    (s : ℂ)
    (hs : ((S.matrix b).map (evaluate z) -
      (evaluate z (derivative c.d) * s) • 1).det = 0) :
    s.re ∈ Set.Ico 0 1 :=
  (S.C.ncf_chart c).residue c.sep S.markCell S.r b z hz s hs

lemma chartSFT (c : S.Chart) (j : S.J) :
    IsSFT ((S.C.chartLog c).obj j).π.hom := by
  change IsSFT ((S.C.chart c).obj j).π
  infer_instance

variable [Fintype I]

abbrev DiskSolution (U : Opens ℂ) (b : S.Frame c I)
    (x : (S.atChart c).probeB (qProbe U) ℂ S.r) (f : I → HolFunc U) :=
  Solution (W := S.markCell) (α := spScalars _) (S.C.chartLog c) (S.chartSFT c)
    (polyProjection c.d) (polyForm c.d) Polynomial.X c.d
    (HolFunc.poly U (algebraMap ℚ ℂ)) (qProbe U) b x f

theorem disk [DiskTheorem] [NcfFacts] (U : Opens ℂ)
    (ball : ∃ z r, 0 < r ∧ (U : Set ℂ) = Metric.ball z r)
    (b : S.Frame c I) (x : (S.atChart c).probeB (qProbe U) ℂ S.r) :
    ∃ f, S.DiskSolution U b x f := by
  have h := S.C.ncf_chart c
  let : IsIso (𝟙 (Sp ℚ[X])) := IsIso.id _
  refine DiskTheorem.solve (h.transverse c.sep) h.projective (h.solid c.sep).adm
    (fun j => (h.ncf j).snc.smooth)
    (s := 𝟙 (Sp ℚ[X])) (Category.id_comp (Sp.map Polynomial.C))
    (hasDeriv_X c.d c.sep) ball (QC.isDiskMap_poly _ _) ?_ b (S.chartSFT c) x
  intro z
  refine (Scheme.pt.pt_id (qProbe U z)).trans ?_
  apply Sp.qLine.symm.injective
  change Sp.qLine.symm (Sp.qLine _) = _
  rw [Sp.qLine.symm_apply_apply, Sp.qLine_symm_apply, QC.diskPt_eval, HolFunc.poly_X]
  rfl

variable {U : Opens ℂ}

lemma chartEvalPt (z : U) :
    (Sp.map (evaluate (z : ℂ))).pt (Sp.pt (RingHom.id ℂ)) = qProbe U z := by
  rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  rfl

namespace DiskSolution
variable {S} {b : S.Frame c I}
  {x : (S.atChart c).probeB (qProbe U) ℂ S.r} {f : I → HolFunc U}

theorem period (h : S.DiskSolution U b x f) (z : U) {y : ℂ} (hy : S.On y) (e : S.At c y z) :
    (S.atPt y).PeriodRel (.id _) S.r
      (∑ i, f i z • S.placeD hy e (b i))
      ((S.ptChart e).pullB ℂ S.r (chartEvalPt z)
        ((S.atChart c).evB ℂ S.r (qProbe U) z rfl x)) := by
  have hn : (S.atPt y).PeriodNRel (.id _) S.r
      (∑ i, f i z • S.placeN hy e (b i))
      ((S.ptChart e).pullB ℂ S.r (chartEvalPt z)
        ((S.atChart c).evB ℂ S.r (qProbe U) z rfl x)) :=
    h.specialize z (S.C.meetLog c (S.ptChartCart e) (e.isUnit hy))
      (S.ptChartCart e) (fun _ => rfl) (chartEvalPt z)
  have := hn.periodRel
  rw [map_sum] at this
  simp_rw [map_smul] at this
  exact this

lemma ode (h : S.DiskSolution U b x f) (z : U) (i : I) :
    evaluate (z : ℂ) c.d * HolFunc.derivative (f i) z +
      ∑ j, evaluate (z : ℂ) (S.matrix b i j) * f j z = 0 := by
  have := congrArg (HolFunc.eval z) (h.horizontal i)
  simp only [map_add, map_mul, map_sum, map_zero, HolFunc.eval_apply, HolFunc.poly_apply] at this
  exact this

end DiskSolution

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
