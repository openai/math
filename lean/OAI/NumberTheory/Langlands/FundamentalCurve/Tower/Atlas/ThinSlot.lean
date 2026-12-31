module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSlot
public import OAI.NumberTheory.Langlands.Prices
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FocusProof
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Thin slots from Lie quotients -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

open ArithmeticIntersections Arith Level Set Filter _root_.MeasureTheory
open scoped Topology

variable [SetupPricesAPI] {B : Base} [B.Valid] {T : Tower B}
  (A : T.Atlas) [A.Valid] [A.Unit]

private theorem prices (q : LieQuotient T.K) :
    Tape.Label.Prices (G := q.G) (A.proj (lie q)) (T.motion q) :=
  SetupPricesAPI.prices ⟨A.phase q, A.full, A.mult⟩

include A in
theorem ambient_of_prices : Ambient B.R :=
  (A.prices ⊥).ambient

theorem narrow_lie (z : T.Z) {U : Set T.Z} (hu : U ∈ 𝓝 z) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : LieQuotient T.K) (f : Profile q.G),
      (A.proj (lie q)).RegularLSC f ∧ (A.proj (lie q)).SlotOK 0 f ∧
      0 < f.mass ∧ f.mass < ε ∧ (A.proj (lie q)).slotCost f ≤ ε * f.mass ∧
      tsupport (f.pull q.proj) ⊆ U := by
  obtain ⟨W,hw,cl,wu⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨I,hI,V,hV,sub⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨q,V',ho,hz,s⟩ := LieQuotient.basis hV
  obtain ⟨f,hr,hok,hm,me,t,k⟩ :=
    (A.prices q).narrow (by norm_num)
      (prod_mem_nhds hI (ho.mem_nhds hz)) he
  refine ⟨q,f,hr,hok,hm,me,k, (closure_minimal ?_ cl).trans wu⟩
  intro y hy
  have g := t (a := TimeGroup.map q.proj y) hy
  exact sub ⟨g.1,s g.2⟩

theorem thin_lie {U : Set T.Z} (hu : U ∈ 𝓝 1) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : LieQuotient T.K) (f : Profile q.G),
      let g := f.pull q.proj
      (A.proj (lie q)).SlotOK 0 f ∧
      0 < g.mass ∧ 0 < g.moment ∧ |g.moment / g.mass - 1| < ε ∧
      tsupport g ⊆ U := by
  obtain ⟨δ,hδ,δε⟩ := exists_between (lt_min he one_pos)
  let s := fun z : T.Z => Real.exp z.1.toAdd
  have co : Continuous s := by unfold s; fun_prop
  obtain ⟨q,f,_,ok,pos,_,_,sp⟩ :=
    A.narrow_lie 1 (inter_mem hu
      (co.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))) he
  let g := f.pull q.proj
  have hm : 0 < g.mass := (f.mass_pull _ q.proj_surjective).symm ▸ pos
  have hi : Integrable (fun z => s z * g z) (TimeGroup.kappa T.K) := by
    exact (g.weight 1).integrable.congr (.of_forall fun z => by simp [s])
  have h : |g.moment / g.mass - 1| ≤ δ := by
    rw [div_sub_one hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm,
      Profile.moment, Profile.mass, ← integral_sub hi g.integrable, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (g.integrable.const_mul δ) (.of_forall fun z => ?_)
    by_cases hz : g z = 0
    · simp [hz]
    rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul, abs_of_nonneg (g.nonneg z)]
    have hs : dist (s z) (s 1) < δ := (sp (subset_tsupport g hz)).2
    simp [s,Real.dist_eq] at hs
    exact mul_le_mul_of_nonneg_right hs.le (g.nonneg z)
  have j := (abs_lt.mp (h.trans_lt (lt_min_iff.mp δε).2)).1
  have p : 0 < g.moment := (div_pos_iff_of_pos_right hm).mp (by linarith only [j])
  exact ⟨q,f,ok,hm,p,h.trans_lt (lt_min_iff.mp δε).1, fun _ hz => (sp hz).1⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
