module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem

import OAI.NumberTheory.Langlands.Reel.Radiance
import OAI.NumberTheory.Langlands.Param.ParamGood

/-!
# Acquisition on towers

Assuming P6 local spine and P7 good primes.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

variable [PeriodRings] [GeoAPI] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem acquire : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire T.K where
  matched g s w h a b := by
    refine Reel.resolve _ _ g _ (Reel.radiance g s w) h a b ?_
    exact (Param.eventually_goodAt _).mono fun _ hv _ _ hz _ hy => hv.roots_eq_of_slice hz hy

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
