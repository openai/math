module

public import OAI.NumberTheory.Langlands.NearDisc.NearAPI
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Values
import OAI.NumberTheory.Langlands.Near.Here
import OAI.NumberTheory.Langlands.Near.Away
import OAI.NumberTheory.Langlands.Near.Journey
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.Affinoid.TateAffinoid
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-!
# Near-disc closure
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.NearDisc

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands

open EtaleTheory Site FF
open scoped Analysis.Langlands.MNA

public theorem api [Theory] [Theta] [TLaws] [Divisors] [Estimates] [ScalarTheory]
    [WittData] [PeriodRings] [PeriodRingModel] [PeriodRealization] [Sen.TateH0]
    [ValuesAPI] : API := by
  have : Near.DiskLaw := by
    refine ⟨fun _ _ => inferInstance, ?_⟩
    intro p _ f h
    rw [Affinoid.isUnit_iff (Cp p)]
    intro y
    let x : D p := ⟨y (TateAlg.X ()), ((Berk.pt y).le_norm _).trans_eq (by rw [TateAlg.norm_X, norm_one])⟩
    have eq : eval x = y := TateAlg.algHom_ext (TateAlg.continuous_eval ..)
      (Affinoid.continuous _) (fun a => by rw [AlgHom.commutes, AlgHom.commutes])
      (fun _ => eval_X x)
    exact eq ▸ h x
  have : Near.PulseLaw := by
    constructor
    intro ℓ n _
    filter_upwards [Metric.ball_mem_nhds _ one_pos] with a ha
    exact tendsto_pow_p_pow ℓ (by rwa [Metric.mem_ball, dist_eq_norm] at ha)
  exact Near.api_of_twist Near.away Near.here

end OAI.NumberTheory.Langlands.NearDisc
