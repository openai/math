module

public import OAI.NumberTheory.Langlands.MonodromyAPI
public import OAI.NumberTheory.Langlands.FRep.Admissible.Effective
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Transfer monodromy from ℚp
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FRep

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
    {G H E : Type} [Group G] [Group H] [Field E] [Algebra ℚ_[p] E]
    {i : G →* Gp p} {X Y : FRep E G}

theorem DRAdmissible.factor (hx : X.DRAdmissible i) :
    ∃ Y : FRep E i.range, Y.DRAdmissible i.range.subtype ∧ Y.comp i.rangeRestrict = X := by
  have hs : Function.Surjective i.rangeRestrict := i.rangeRestrict_surjective
  obtain ⟨Y, rfl⟩ := hx.adm.factor (BdR.action i) _ hs (fun _ _ eq =>
    congrArg (BdR.rep i.range.subtype) eq)
  exact ⟨Y, (admissible_comp_iff (σ := BdR.rep i.range.subtype) _ hs).mp hx, rfl⟩

variable [TopologicalSpace G] [TopologicalSpace H]

theorem PotStAdmissible.iso (hx : X.PotStAdmissible i) (e : X.Iso Y) :
    Y.PotStAdmissible i :=
  let ⟨U, hU, hx⟩ := hx
  ⟨U, hU, hx.adm.iso (e.comp U.subtype)⟩

theorem PotStAdmissible.comp (hx : X.PotStAdmissible i) {j : H →* G}
    (hj : Continuous j) : (X.comp j).PotStAdmissible (i.comp j) := by
  obtain ⟨U, hU, hx⟩ := hx
  let V := U.comap j
  exact ⟨V, hU.preimage hj, hx.adm.comp ((j.comp V.subtype).codRestrict U fun g => g.prop)⟩

end FRep

open FRep

theorem PeriodMonodromy.transfer [PeriodRings]
    (h : ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (Gp p)), IsOpen (H : Set (Gp p)) →
      ∀ X : FRep ℚ_[p] H, X.DRAdmissible H.subtype → X.PotStAdmissible H.subtype) :
    PeriodMonodromy := by
  constructor
  intro p _ G E _ _ _ _ _ i hi hc X hx
  obtain ⟨Y, hy, rfl⟩ := hx.factor
  suffices Y.PotStAdmissible i.range.subtype from
    this.comp (j := i.rangeRestrict) (hc.subtype_mk _)
  obtain ⟨F, hF, Z, e⟩ := hy.adm.exists_descent (BdR.action _)
  have hz := (dRAdmissible_baseChange_iff E).mp (hy.iso e.symm)
  have hz' := h p i.range hi _ ((dRAdmissible_restrict_iff ℚ_[p]).mpr hz)
  have hz'' := (potStAdmissible_restrict_iff ℚ_[p]).mp hz'
  exact ((potStAdmissible_baseChange_iff E).mpr hz'').iso e

end OAI.NumberTheory.Langlands
