module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reflux
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Slipstream
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Bare

/-! # The special cycle as ECy -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
open AG Space

variable {R : Roster} {S : Shape R} {T : Trait S} {l : ℕ} [NeZero l]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

variable {M : Model (Layer.plain S l) T}

private lemma plain_water [ECyAPI R.k] [ChartDimAPI R.k] :
    (Layer.plain S l).streamWater = waterOf (S.strand l) (S.rawDim l + 1) := by
  have nz : NeZero (Layer.plain S l).level := (inferInstance : NeZero l)
  rw [Layer.streamWater, dite_eq_left nz]
  exact ECy.pull_id _

variable [ECyAPI R.k] [ChartDimAPI R.k]
  [CycleAPI R.k] [CarrierAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k]

lemma Reflux.sea (v : M.Valid) (h : M.Reflux) (base : PerfectQP (Layer.plain S l).space) :
    ∃ θ : M.farm.Current S.dim,
      ECy.push M.map θ = (Layer.plain S l).streamWater ∧
      ECy.eval (𝟙 _) (M.farm.deposit S.dim θ) = M.foam := by
  let x := Classical.epsilon M.TotalCurrent
  obtain ⟨gx,ex⟩ : M.TotalCurrent x := Classical.epsilon_spec h.current.exists
  obtain ⟨θ,e⟩ := ECy.exists_eval_id h.model gx
  have := h.model.good
  refine ⟨θ,?_,?_⟩
  · have e0 : ECy.eval (𝟙 _) (ECy.push M.map θ) = strandBase := by
      rw [ECy.eval_push v.proper base.chart (.id_horiz _),e,ex]
    rw [plain_water]
    apply ECy.eval_id_injective base
    have : ∃ z : ECy _ _, ECy.eval (𝟙 _) z = strandBase :=
      ⟨_,e0⟩
    exact e0.trans (Classical.epsilon_spec this).symm
  · have d : (eulerAt M.param.sec M.spIncl).HasDegree
        (S.rawDim l + 1 - S.rawDim l) := by
      simpa using eulerAt_degree (QC.unit_isLine _) M.param.sec
        h.closed.carries h.range.ge
    rw [foam, dite_eq_left (inferInstance : Good M.space)]
    refine Eq.trans ?_ (congrArg _ e)
    exact ECy.eval_cap h.model.charted h.surface.charted
      (h.surface.rep h.model.charted _) h.surface_dim d
      h.model.chart (.id_horiz _) θ

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
