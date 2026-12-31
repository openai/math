module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WPeriod
public import OAI.ArithmeticGeometry.Langlands.PlusSt.RawFrame

/-!
# Raw-to-W bridge

Hypothesis of an effective raw comparison with the specified Frobenius,
monodromy, Galois matrices; and passage to integral-period inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands


variable [FF.Theory]

def Spread.Raw (P : Spread) (S : Sheet P.E (AbsGal P.F) P.d) : Prop :=
  ∃ _ : NormedAlgebra ℚ_[P.p] S.K, ∃ w : ℕ, ∃ F : BoxMat P.d S.K,
    F ^ P.f = S.ι.mapMatrix S.Φ ∧
    Nonempty (PlusSt.RawFrame w F (S.ι.mapMatrix S.N) P.base.galMap
      (fun g => S.ι.mapMatrix (S.A (P.loc.galMap g))))

class RawToW : Prop where
  periods (P : Spread) (S : Sheet P.E (AbsGal P.F) P.d) :
    P.Raw S → P.HasWPeriods S

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
