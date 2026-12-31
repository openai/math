module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.High
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-! Contact time marginal and translation laws at levels. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt

open _root_.MeasureTheory Contact TimeGroup Set

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} [L.CompactLaws]
    (x : L.CompactPt)

theorem hasPeriod_stab :
    HasPeriod (stab L.K x) (Place.ratEquiv.symm x.label).period :=
  Place.hasPeriod _ _ x.times

theorem ae_compactLaw_orbit :
    ∀ᵐ y ∂L.compactLaw x.label, y ∈ MulAction.orbit L.Z x :=
  (L.ae_compactLaw _).mono fun y hy => (x.label_eq y).mp hy.symm

theorem integral_fiber [SecondCountableTopology L.K] (A : Profile L.K) :
    ∫ y, A.fiber x y ∂L.compactLaw x.label = A.mass :=
  A.fiber_integral x x.hasPeriod_stab x.ae_compactLaw_orbit

end

variable [HaveContact] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {L : T.Level} (x : L.CompactPt)

theorem marginal_contact :
    ((L.contact x).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
      positiveMarginal (Place.ratEquiv.symm x.label).period := by
  have h := L.contact_eq_contactOn x.label x.eval
  rw [x.compactPt_eval] at h
  rw [h, PlacePt.marginalOn, PlacePt.rational_eq_label]
  rw [PlacePt.asCompactPt, asPlacePt, label_compactPt]

theorem high_contact :
    High (stab L.K x) (Place.ratEquiv.symm x.label).period (L.contact x) :=
  ⟨x.good_contact, x.hasPeriod_stab, x.marginal_contact⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt
