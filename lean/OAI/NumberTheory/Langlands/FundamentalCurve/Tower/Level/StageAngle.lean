module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.TimeGroup.Back
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
# Using the diagonal-length rule with motions of any Lie level

Use `liftCorrection` in the tower of the active realization in
`HaveDiagActual.germLaw`. By `DiagLaws.residue_lift`, to compute the
residue of a stage input at the corrected address one can thus use
**any** lift of the manuscript address at that stage.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup ArithmeticIntersections Filter
open scoped Topology

variable [LevelSampleAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]

theorem Level.liftCorrection (L : T.Level) (γ : ReturnGerm B.P) :
    ∃ θ : PIndex B.P → T.Z,
      Tendsto θ γ.filter (𝓝 (γ.theta T.sample)) ∧
      ∀ i, TimeGroup.map L.proj ((θ i)⁻¹ * tauBack i.1) =
        ((Multiplicative.ofAdd (-logPrime i.2.1),
          (L.sample.h i.2.1 i.2.2)⁻¹) : L.Z) := by
  choose g hg using fun i : PIndex B.P => L.proj_surjective (L.sample.h i.2.1 i.2.2)
  let b := (γ.ultra.map g).lim
  have hb : Tendsto g γ.filter (𝓝 b) := (γ.ultra.map g).le_nhds_lim
  let c := (γ.theta T.sample).2
  have hc : L.proj b = L.proj c := by
    apply tendsto_nhds_unique ((L.proj.continuous.tendsto _).comp hb)
    have e := (continuous_snd.tendsto _).comp (γ.tendsto_theta L.sample)
    rw [← L.theta γ] at e
    exact e.congr (fun i => (hg i).symm)
  refine ⟨fun i => ((T.sample.theta i).1, g i * b⁻¹ * c), ?_, ?_⟩
  · apply Tendsto.prodMk_nhds ((continuous_fst.tendsto _).comp (γ.tendsto_theta T.sample))
    change Tendsto _ _ (𝓝 c)
    simpa only [mul_inv_cancel, one_mul] using (hb.mul_const b⁻¹).mul_const c
  intro i
  apply Prod.ext
  · change Multiplicative.ofAdd (-pTime i + -i.1) = Multiplicative.ofAdd (-logPrime i.2.1)
    apply congrArg
    unfold pTime
    abel
  · change L.proj ((g i * b⁻¹ * c)⁻¹ * 1) = _
    rw [mul_one, map_inv, map_mul, map_mul, map_inv, hc, inv_mul_cancel_right, hg]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
