module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.Transfer.LocalRamification
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree

/-!
# Arithmetic Jacobian estimate in bounded relative degree

Final deduction: use the conjugacy data to produce an arithmetic limit,
apply the slope tensor bound over the invariant field to the tensor norm
of a differential, and compare the local and global computations.
-/

namespace OAI.NumberTheory.Vojta.Unbounded

open OAI.NumberTheory.Vojta.Geometry Transfer
open Filter MeasureTheory Module OAI.NumberTheory.Transcendence.Arith

public theorem relativeJacobianBound_of_rationalJacobian (r : RationalJacobianBound) : RelativeJacobianBound := by
  have htensor : TensorBound := tensorBound InvariantTheory.tensorPrinciple dlogIsometry
  intro ι K B F _ _ _ _ _ _ _ _ u eval heval hdeg H hH hc hsmall I _ _ b A _ _ f hf J hJ hn ε hε
  apply ArithmeticJacobian.no_bad
  intro sel bad
  -- Compile the data, take the GVF limit and restrict to the invariant field.
  obtain ⟨W⟩ := exists_witness heval hdeg hH hc hsmall (fun p : A × I => f p.1 p.2)
  have := ArithmeticJacobian.countable W.E
  have : Countable W.L := (algebraMap W.L W.E).injective.countable
  have := ArithmeticJacobian.finite_der W.L W.E
  obtain ⟨ℓ⟩ := ArithmeticLimit.construct H W.φ hH W.small
  have steps := W.baseSeq.steps ℓ
  have jac := W.baseSeq.logJac ℓ r hH hc W.small
  let G := ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)
  have triv v q : G.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change ℓ.G.abs v (algebraMap W.L W.E _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.trivial_rat ℓ v q
  obtain ⟨m, hm, localBound⟩ := ArithmeticJacobian.exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  -- Every conjugate has a cost of negative integral.
  choose C hint hneg hpays using fun g => W.negative ℓ f J sel g hf hH hε bad
  have neg : (∫ v, ∑ g, C g v ∂ℓ.G.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => hneg g) Finset.univ_nonempty
  -- But their sum bounds our tensor locally, contradicting TensorBound.
  refine neg.not_ge (htensor W.L ℓ.V ℚ G _ (.of_forall triv) steps jac _ m hm _
    (integrable_finsetSum _ (fun g _ => hint g)) (.of_forall fun v => ?_))
  refine localBound (ℓ.G.abs v) (ℓ.G.nonarch v) (W.ball ℓ v) (fun g => C g v) (fun g => ?_)
  obtain ⟨a, hp⟩ := hpays g v
  refine ⟨a, fun d hd => ?_⟩
  refine (W.spot_bound ℓ v g dlogIsometry (fun p => hf p.1 p.2) (fun i => (a, i)) hp d hd).trans_eq ?_
  rw [Real.exp_add, Real.exp_log ((ℓ.G.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end OAI.NumberTheory.Vojta.Unbounded
