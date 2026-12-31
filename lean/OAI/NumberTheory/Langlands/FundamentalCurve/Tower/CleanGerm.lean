module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.TimeGroup.Back
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon

/-!
# Choose germ and offsets for a clean Lie formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped Topology

variable [LevelSampleAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]

theorem clean_germ (q : LieQuotient T.K) :
    ∃ (γ : ReturnGerm B.P) (θ : PIndex B.P → T.Z),
      Tendsto θ γ.filter (𝓝 (γ.theta T.sample)) ∧
      ∀ i, TimeGroup.map q.proj ((θ i)⁻¹ * tauBack i.1) =
        ((T.motion q).alpha i.2.1 i.2.2)⁻¹ := by
  obtain ⟨γ,_,_,hg⟩ := (Level.full : T.Level).horizon.exists_return _
    (Ultrafilter.of_le (atTop : Filter ℝ)) 1
  change γ.theta T.sample = 1 at hg
  have hm := (Level.lie q).theta γ
  rw [hg,map_one] at hm
  let f := (Level.lie q).sample.theta
  have hf : Tendsto f γ.filter (𝓝 1) := hm.symm ▸ γ.tendsto_theta _
  choose x hx using fun i => q.proj_surjective (f i).2
  have hv : q.proj (γ.lim x) = 1 := tendsto_nhds_unique
    (((map_continuous q.proj).tendsto _).comp (γ.tendsto_lim x))
    (((continuous_snd.tendsto _).comp hf).congr (fun i => (hx i).symm))
  refine ⟨γ,fun i => ((f i).1,x i * (γ.lim x)⁻¹), ?_,fun i => ?_⟩
  · rw [hg]
    exact ((continuous_fst.tendsto _).comp hf).prodMk_nhds
      (by simpa using (γ.tendsto_lim x).mul_const (γ.lim x)⁻¹)
  apply Prod.ext
  · change -(logPrime i.2.1 - i.1) + -i.1 = -logPrime _
    ring
  · change q.proj ((x i * (γ.lim x)⁻¹)⁻¹ * 1) = (f i).2⁻¹
    rw [mul_one,map_inv,map_mul,map_inv,hv,inv_one,mul_one,hx]
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
