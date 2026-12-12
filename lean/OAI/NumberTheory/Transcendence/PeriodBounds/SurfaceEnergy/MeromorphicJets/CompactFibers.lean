module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# A small compactness lemma

For a linear relation with compactness over convergent targets.
Doesn't require a completion argument; only require compactness
when the limit is zero or one of the targets of interest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open Set Filter Metric
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Compactness at y. -/
def Squeeze (G : Submodule ℂ (E × F)) (y : F) : Prop :=
  ∀ {ι : Type} (l : Ultrafilter ι) {f : ι → E} {g : ι → F} {B : ℝ},
    (∀ i, (f i, g i) ∈ G) → (∀ᶠ i in l, ‖f i‖ ≤ B) →
    Tendsto g l (𝓝 y) → ∃ x, (x,y) ∈ G ∧ Tendsto f l (𝓝 x)

namespace Squeeze

def fiber (G : Submodule ℂ (E × F)) : Submodule ℂ E :=
  G.comap (LinearMap.inl ..)

variable {G : Submodule ℂ (E × F)} {y : F}

lemma finite (sq : Squeeze G 0) : FiniteDimensional ℂ (fiber G) := by
  apply FiniteDimensional.of_isCompact_closedBall ℂ zero_lt_one (c := 0)
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro l hl
  obtain ⟨x,hx,ht⟩ := sq l (f := Subtype.val) (B := 1) (fun i => i.property)
    (mem_of_superset hl (fun i hi => mem_closedBall_zero_iff.mp hi)) tendsto_const_nhds
  let t : fiber G := ⟨x,hx⟩
  have h : Tendsto id l (𝓝 t) := tendsto_subtype_rng.mpr ht
  exact ⟨t,isClosed_closedBall.mem_of_tendsto h hl,tendsto_id'.mp h⟩

private lemma lift_limit (sq : Squeeze G y) {f : ℕ → E} {g : ℕ → F} {B : ℝ}
    (h : ∀ n, (f n, g n) ∈ G) (hb : ∀ᶠ n in atTop, ‖f n‖ ≤ B)
    (ht : Tendsto g atTop (𝓝 y)) :
    ∃ x, (x,y) ∈ G ∧ Tendsto f (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 x) :=
  sq _ h (hb.filter_mono (Ultrafilter.of_le _)) (ht.mono_left (Ultrafilter.of_le _))

lemma bound (sq : Squeeze G 0) :
    ∃ C > (0:ℝ), ∀ y, (∃ x, (x,y) ∈ G) → ∃ x, (x,y) ∈ G ∧ ‖x‖ ≤ C * ‖y‖ := by
  have := sq.finite
  obtain ⟨p,hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional (fiber G)
  let bad := {y | ∃ x, (x,y) ∈ G ∧ ‖x‖ = 1 ∧ p x = 0}
  have hzero : 0 ∉ closure bad := by
    intro hc
    obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hc
    choose f hf hn hk using hg
    obtain ⟨x,hx,hlim⟩ := lift_limit sq hf (.of_forall fun n => (hn n).le) ht
    have nx : ‖x‖ = 1 := tendsto_nhds_unique_of_eventuallyEq hlim.norm tendsto_const_nhds
      (.of_forall hn)
    have px : p x = 0 := tendsto_nhds_unique_of_eventuallyEq
      ((p.continuous.tendsto x).comp hlim) tendsto_const_nhds (.of_forall hk)
    have : x = 0 := congrArg Subtype.val ((hp ⟨x,hx⟩).symm.trans px)
    simp [this] at nx
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hzero)
  refine ⟨r⁻¹,inv_pos.mpr hr,fun y ⟨t,ht⟩ => ?_⟩
  let x := t - (p t : E)
  have hx : (x,y) ∈ G := by
    simpa using G.sub_mem ht (show ((p t : E),0) ∈ G from (p t).property)
  have hk : p x = 0 := by unfold x; rw [map_sub, hp, sub_self]
  refine ⟨x,hx,?_⟩
  rw [le_inv_mul_iff₀ hr]
  by_cases hz : x = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  let a := (‖x‖ : ℂ)⁻¹
  have na : ‖a‖ = ‖x‖⁻¹ := by simp [a]
  have mem : a • y ∈ bad := ⟨a • x,G.smul_mem a hx,
    by rw [norm_smul, na, inv_mul_cancel₀ hn.ne'], by rw [map_smul, hk, smul_zero]⟩
  have : r ≤ ‖a • y‖ := le_of_not_gt fun h => hr' (mem_ball_zero_iff.mpr h) (subset_closure mem)
  rwa [norm_smul, na, le_inv_mul_iff₀ hn, mul_comm] at this

lemma closed_at (sq : Squeeze G y) (sq0 : Squeeze G 0)
    (h : y ∈ closure {b | ∃ x, (x,b) ∈ G}) :
    ∃ x, (x,y) ∈ G := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp h
  obtain ⟨C,hC,hb⟩ := sq0.bound
  choose f hf hfb using (fun n => hb _ (hg n))
  have he := (ht.norm.const_mul C).eventually
    (gt_mem_nhds (lt_add_one (C * ‖y‖)))
  obtain ⟨x,hx,-⟩ := lift_limit sq hf (he.mono fun n hn => (hfb n).trans hn.le) ht
  exact ⟨x,hx⟩

lemma separate (sq : Squeeze G y) (sq0 : Squeeze G 0) (hn : ¬∃ x, (x,y) ∈ G) :
    ∃ p : F →ₗ[ℂ] ℂ, p y ≠ 0 ∧ (∀ b, ‖p b‖ ≤ ‖b‖) ∧
      ∀ x b, (x,b) ∈ G → p b = 0 := by
  let R : Submodule ℂ F := {
    carrier := {b | ∃ x, (x,b) ∈ G}
    zero_mem' := ⟨0,G.zero_mem⟩
    add_mem' := fun ⟨x,h⟩ ⟨t,k⟩ => ⟨x+t,G.add_mem h k⟩
    smul_mem' := fun c _ ⟨x,h⟩ => ⟨c • x,G.smul_mem c h⟩
  }
  have h : ‖R.mkQ y‖ ≠ 0 := fun h =>
    hn (sq.closed_at sq0 (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure.mp h))
  obtain ⟨p,hp,hy⟩ := exists_dual_vector ℂ _ h
  refine ⟨p.toLinearMap.comp R.mkQ, ?_, fun b => ?_, fun x b hx => ?_⟩
  · change p _ ≠ 0
    rw [hy]
    exact Complex.ofReal_ne_zero.mpr h
  · refine (p.le_opNorm _).trans ?_
    rw [hp, one_mul]
    exact Submodule.Quotient.norm_mk_le ..
  · have hb : R.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero R).mpr ⟨x,hx⟩
    rw [LinearMap.comp_apply, hb, map_zero]

end Squeeze

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
