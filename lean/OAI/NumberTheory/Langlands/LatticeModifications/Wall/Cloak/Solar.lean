module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Daylight
public import OAI.NumberTheory.Langlands.AG.EulerPower
public import OAI.NumberTheory.Langlands.AG.ECy.Cap
import OAI.NumberTheory.Langlands.AG.ECy.Fork
import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

/-! # Solar split -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

namespace Cloak
variable {n : ℕ+} {M : Model (Layer.plain S l) T}

abbrev massDim (S : Shape R) (l : ℕ) := (Layer.plain S l).fdim S.dim

/-- Cycle inputs for calibration. -/
structure Solar (B : Cloak M n) where
  valid : M.Valid
  strict : PerfectQP B.S.space
  bubble : PerfectQP B.Q.space
  dim : DimLE M.special.space (massDim S l)
  t : Cy M.space
  x : Cy B.S.space
  y : Cy B.Q.space
  dt : t ∈ Cy.graded _ (massDim S l + 1)
  dx : x ∈ Cy.graded _ (massDim S l)
  dy : y ∈ Cy.graded _ (massDim S l)
  push : Cy.classMap _ (Cy.push M.map t) = ECy.eval (𝟙 _) (Layer.plain S l).streamWater
  cut : Cy.eCut (M.param.sec ^ (n : ℕ)) t =
    ((n:ℕ) : ℚ) • (Cy.push (B.s ≫ M.spIncl) x + Cy.push (B.q ≫ M.spIncl) y)

namespace Solar

variable {B : Cloak M n} (L : Solar B)
  [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [ChartDimAPI R.k] [ECyAPI R.k]
  [EulerOnAPI R.k]

lemma rise (h : Morning S l) :
    ∃ (θ : M.farm.Current S.dim) (y : ECy B.Q.space (massDim S l)),
      ECy.eval (𝟙 _) y = Cy.classMap _ L.y ∧
      ECy.push M.map θ = (Layer.plain S l).streamWater ∧
      ECy.clip (Set.range (ptMap B.q)) (M.farm.deposit S.dim θ) = ECy.push B.q y := by
  have ht := L.valid.proper.rep.domain h.plain
  obtain ⟨hf,pf,cf⟩ := h.sp L.valid
  have s : PQPProper B.s := .of_closedImm L.strict.charted hf.charted B.s_closed
  have q : PQPProper B.q := .of_closedImm L.bubble.charted hf.charted B.q_closed
  have ps := s.bproper_of_target hf
  have pq := q.bproper_of_target hf
  have := h.plain.good
  have := ht.good
  have := hf.good
  have := L.strict.good
  have := L.bubble.good
  obtain ⟨θ,eθ⟩ := ECy.exists_eval_id ht (Cy.classMap_grade L.dt)
  obtain ⟨x,ex⟩ := ECy.exists_eval_id L.strict (Cy.classMap_grade L.dx)
  obtain ⟨y,ey⟩ := ECy.exists_eval_id L.bubble (Cy.classMap_grade L.dy)
  refine ⟨θ,y,ey,ECy.eval_id_injective h.plain ?_,?_⟩
  · rw [ECy.eval_push L.valid.proper ⟨h.plain,ChartedAPI.etale_isIso _⟩ (.id_horiz _),
      eθ,← Cy.classMap_push (L.valid.proper.bproper_of_target h.plain),L.push]
  have e : M.farm.deposit S.dim θ = ECy.push B.s x + ECy.push B.q y := by
    apply ECy.eval_id_injective hf
    have ch : PQPChart (𝟙 M.special.space) := ⟨hf,ChartedAPI.etale_isIso _⟩
    have rank : (QC.unit M.space).HasRank 1 := QC.unit_isLine _
    have d : (eulerAt M.param.sec M.spIncl).HasDegree
        (massDim S l + 1 - massDim S l) := by
      simpa using eulerAt_degree rank M.param.sec cf le_rfl
    change ECy.eval (𝟙 _) (ECy.cap (eulerAt M.param.sec M.spIncl) _ θ) = _
    rw [ECy.eval_cap ht.charted hf.charted pf.rep L.dim d ⟨ht,ChartedAPI.etale_isIso _⟩
        (.id_horiz _),
      map_add,ECy.eval_push s ch (.id_horiz _), ECy.eval_push q ch (.id_horiz _),
      eθ,ex,ey,← Cy.classMap_push ps,← Cy.classMap_push pq,← map_add]
    exact Cy.eulerAt_eval_pow M.param.sec cf n.pos (by
      rw [L.cut,map_add,Cy.push_comp ps cf.proper,Cy.push_comp pq cf.proper])
  have bs := L.strict.charted.dimLE_immersion hf.charted
    (ChartDimAPI.closed_immersion B.s_closed) L.dim
  have bq := L.bubble.charted.dimLE_immersion hf.charted
    (ChartDimAPI.closed_immersion B.q_closed) L.dim
  rw [e]
  refine ECy.clip_fork hf.charted L.strict.charted L.bubble.charted L.dim bs bq s q ?_ x y
  rw [Set.preimage_compl,B.range,← EStamp.pull_supp B.s_equivariant.map]
  exact ⟨(EStamp.closed_supp _).isOpen_compl,B.strict⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Solar
