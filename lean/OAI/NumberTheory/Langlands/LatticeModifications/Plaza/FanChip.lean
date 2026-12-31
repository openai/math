module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
public import OAI.NumberTheory.Langlands.Plaques.WeightAction

/-!
# Fan marker plaques
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveLocale] (f : S.FanMap) {p : Nat.Primes} (l : S.Scope p)

/-- Weight indicator of a fan panel. -/
abbrev fanChip :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.chip (f.small_panel l)

/-- Computing this chip via the plaque corresponding to the coin. -/
lemma is_fanChip :
    letI := (l.setting Unit).action
    ∃ h : (l.setting Unit).plaques.diagram ⁻¹' f.coin l ∈ (l.setting Unit).plaques.small,
      (l.setting Unit).plaques.chip h = fanChip f l := by
  let := (l.setting Unit).action
  rw [f.diagram_preimage_coin]
  exact ⟨f.small_panel l, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
