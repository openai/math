module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Beat.Brake
public import OAI.NumberTheory.Langlands.ContactBox
public import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-!
# Finite uniform delay by the local contact tail theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open _root_.MeasureTheory Tower TimeGroup

namespace Beat

variable [HaveLevelContact]
    {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [FiniteContactTail T.K]

lemma finite (b : Beat) (q : LieQuotient T.K)
    (p : Nat.Primes) (x : T.high.CompactPt) (h : x.label = p) :
    T.high.contact x (b.band q) < ⊤ := by
  rw [show T.high.contact x = x.asPlacePt.contact from rfl,
    x.asPlacePt.contact_apply (b.band_meas q) (fun z w => Set.ext_iff.mp (b.band_conj q z) w),
    x.asPlacePt.rational_eq_label]
  erw [h,Place.ratEquiv_symm_some]
  apply lt_of_le_of_lt _ (tsum_contact_kernelTail q.proj b.t)
  refine le_trans ?_ (ENNReal.le_tsum (FinPlace.ratEquiv.symm p))
  apply measure_mono
  rintro z ⟨⟨l,r⟩,n⟩
  exact ⟨abs_le.mpr ⟨l.le,r⟩,fun h => n (congrArg Prod.snd h)⟩

end Beat
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
