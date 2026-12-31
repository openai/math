module

public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import OAI.NumberTheory.Langlands.RingHom.Explicit
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-!
# The conductor with absolute different contribution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Analysis.Langlands Langlands

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {W W' : Type*}
  [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W'] [UpperRam W']

/-- Log conductor including absolute different; designed to be invariant under induction. -/
def augArtin (P : Param (W × SU2)) : ℝ :=
  (P.artin + P.dim * absDiffExp K) * Real.log (resCard K)

lemma augArtin_eq_of_artin (f : K →+* L) (hf : Continuous f)
    {P : Param (W × SU2)} {P' : Param (W' × SU2)}
    (hd : P.dim = f.degree * P'.dim)
    (ha : P.artin = resDegree K L * (P'.artin + P'.dim * diffExp K L)) :
    P.augArtin K = P'.augArtin L := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  have hdeg : f.degree = ramIndex K L * resDegree K L :=
    (ramIndex_mul_resDegree K L).symm
  rw [augArtin, augArtin, hd, ha, hdeg, absDiffExp_tower K L, resCard_eq_pow K L]
  push_cast
  rw [Real.log_pow]
  ring

end OAI.NumberTheory.Langlands.Param
