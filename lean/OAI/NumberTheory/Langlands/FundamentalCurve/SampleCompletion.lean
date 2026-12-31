module

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CompletionUnique

public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SampleChoice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.FamilyQuotient.SampleProjectionAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.WireSys.ActAverage

/-!
# The full sample gives a completion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Topology TimeGroup

variable {B : Base} {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

private lemma horizon (L : T.Level) : L.sample.IsHorizon 1 := by
  cases L with
  | full => exact T.approximates.horizon
  | lie q =>
    have hm := Valid.level (T := T) q
    exact hm.horizon.isHorizon hm.measurable_h

private lemma valid (hp : B.P.Valid) (L : T.Level) : L.sample.Valid 1 :=
  ⟨horizon L, hp.mono (Set.subset_univ _)⟩

private lemma selected (L : T.Level) (γ : ReturnGerm B.P) : γ.Selected L.sample := by
  cases L with
  | full => exact T.approximates.selected _
  | lie q => exact (T.motion q).selected_of_sparse (Valid.level q).retained_mem _

private lemma theta (L : T.Level) (γ : ReturnGerm B.P) :
    TimeGroup.map L.proj (γ.theta T.sample) = γ.theta L.sample := by
  cases L with
  | full => rfl
  | lie q => exact T.approximates.theta ..

private lemma projects (L : T.Level) : T.sample.Projects L.sample L.proj :=
  ⟨L.proj_surjective, fun γ => iff_of_true (T.approximates.selected γ) (selected L γ), theta L⟩

section
variable [CoreAPI] [B.Valid] [B.R.NeutralTensor]

private theorem completedSample (hp : B.P.Valid) : T.CompletedBy T.sample.D := by
  have hs : T.sample.Action := (valid hp (.full (T := T))).action
  let a := T.sample.D
  have hq (q : LieQuotient T.K) :
      a.QuotientAction (T.motion q).D (TimeGroup.map q.proj).toMonoidHom :=
    (projects (.lie q)).quotient.quotient hs (valid hp _).action
  refine ⟨fun q => (hq q).comp_le, ?_⟩
  intro X p
  refine ⟨fun hx => ?_, ?_⟩
  · have : a.sub.sys.Complete := hs.D_complete
    have ha : a.action.IsContinuous := hs.D_continuous
    let H (q : LieQuotient T.K) := (TimeGroup.map q.proj).toMonoidHom.ker
    have hK (q) : IsCompact (H q : Set T.Z) := by
      have h := (TimePreserving.map q.proj).isProperMap
      exact h.isCompact_preimage (K := {1}) isCompact_singleton
    have hb (U) (hU : U ∈ 𝓝 (1 : T.Z)) : ∃ q, (H q : Set T.Z) ⊆ U := by
      have hm : (fun x => (1,x)) ⁻¹' U ∈ 𝓝 (1 : T.K) :=
        (continuous_const.prodMk continuous_id).continuousAt hU
      obtain ⟨q,hq'⟩ := LieQuotient.exists_kernel_subset hm
      refine ⟨q, ?_⟩
      rintro ⟨t,x⟩ (e : (t, q.proj x) = (1,1))
      obtain ⟨rfl, ex⟩ := Prod.mk.inj e
      exact hq' ((q.proj_eq_one _).mp ex)
    let x : a.sub.sys.pred X := ⟨p, hx⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q,y,hy,d⟩ := ha.exists_approx_fix H hK hb x hε
    refine ⟨a.sub.incl y, ⟨q, ?_⟩, ?_⟩
    · rw [← (hq q).fix_ker, a.mem_fix]
      refine ⟨a.sub.incl_mem y, fun z hz => ?_⟩
      rw [a.eval_incl, hy z hz]
    · change dist (a.sub.incl x) _ < _
      rwa [Emb.dist_app]
  · exact fun hp => closure_minimal (t := {p | a.sub.mem p})
      (by rintro p ⟨q,h⟩; exact (hq q).sub_le h) (hs.D_closed X) hp

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower ArithmeticIntersections

theorem levelSampleAPI [CoreAPI] (hp : ∀ (B : Base) [B.Valid], B.P.Valid) :
    LevelSampleAPI where
  horizon := horizon
  system L := by
    cases L with
    | lie q => rfl
    | full => exact (completedSample (hp _)).eq
  selected := selected
  theta {B} _ {T} _ _ {L M} h γ := by
    rw [← Tower.theta M, ← Tower.theta L]
    apply Prod.ext
    · rfl
    · exact Level.projOfLE_proj h _

end OAI.NumberTheory.Langlands.FundamentalCurve
