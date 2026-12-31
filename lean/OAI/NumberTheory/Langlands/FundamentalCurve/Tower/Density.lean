module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.WireSys.ActAverage
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Density of Lie stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable (T) [T.ProductLaws]

/-- Axiswise approximation preserving symmetries. -/
theorem approx_stage (p : (T.prod J).pred X) (y : J) {ε : ℝ} (h : 0 < ε) :
    ∃ (q : LieQuotient T.K) (p' : (T.prod J).pred X),
      (T.stage y (.lie q)).mem p' ∧ dist p p' < ε ∧
        ∀ z, T.act z p = p → T.act z p' = p' := by
  let f : T.K →* T.Z := MonoidHom.inr _ _
  have hc : ((T.actionAt y).comp f).IsContinuous := fun _ r =>
    (T.continuous_actAt y r).comp (continuous_const.prodMk continuous_id)
  obtain ⟨q,p₀,hm,hp⟩ := hc.exists_approx_fix (fun q : LieQuotient T.K => q.kernel)
    (fun q => (Level.lie q).isClosed_kernel.isCompact)
    (fun _ h => LieQuotient.exists_kernel_subset h) p h
  let U := T.stage y (.lie q)
  have : U.sys.Complete := by unfold U stage; infer_instance
  obtain ⟨p',hm',hmin,hfix⟩ := U.exists_nearest p
  exact ⟨q, p', hm', (hmin p₀ (T.mem_stage.mpr hm)).trans_lt hp,
    fun z hz => hfix _ hz (T.stage_stable _ _ z)⟩

theorem approx_stages_invariant (p : (T.prod J).pred X) (ε : ℝ) (h : 0 < ε) :
    ∃ (q : LieQuotient T.K) (p' : (T.prod J).pred X),
      (T.stages (fun _ => .lie q)).mem p' ∧ dist p p' < ε ∧
        ∀ z, T.act z p = p → T.act z p' = p' := by
  classical
  let := Fintype.ofFinite J
  suffices ∀ s : Finset J, ∃ (q : LieQuotient T.K) (p' : (T.prod J).pred X),
      (∀ y ∈ s, (T.stage y (.lie q)).mem p') ∧ dist p p' < ε ∧
        ∀ z, T.act z p = p → T.act z p' = p' by
    simpa only [Finset.mem_univ, true_implies, mem_stages] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊥, p, by simp, by rwa [dist_self], fun _ hz => hz⟩
  | @insert y s _ ih =>
    obtain ⟨q,p₀,hm,hp,hfix⟩ := ih
    obtain ⟨r,p',hm',hp',hfix'⟩ := T.approx_stage p₀ y (sub_pos.mpr hp)
    refine ⟨q ⊔ r, p', ?_, (dist_triangle _ _ _).trans_lt (lt_sub_iff_add_lt'.mp hp'),
      fun z hz => hfix' z (hfix z hz)⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact T.stage_mono _ (Level.lie_le_lie.mpr le_sup_right) hm'
    · exact T.stage_mono _ (Level.lie_le_lie.mpr le_sup_left) (T.mem_stage.mpr fun k hk =>
        hfix' _ (T.mem_stage.mp (hm i hi) k hk))

theorem approx_stages (p : (T.prod J).pred X) (ε : ℝ) (h : 0 < ε) :
    ∃ (q : LieQuotient T.K) (p' : (T.prod J).pred X),
      (T.stages (fun _ => .lie q)).mem p' ∧ dist p p' < ε := by
  obtain ⟨q,p',hm,hp,_⟩ := T.approx_stages_invariant p ε h
  exact ⟨q,p',hm,hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
