module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Scope
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Saw
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid

/-!
# Course margins and matches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real
open GField Incidence Restr

variable {K : GField} {b : Base} {t : ℕ} {H M : ℝ} {v : FinPlace K}
variable {s : FieldAt b} {P : Plan s}

lemma coeff_bound {G : Type} [Finite G] {P : PhaseData G} (v : P.Valid)
    (m : Chart P) : 1 ≤ m.coeff := by
  have : Nonempty P.Row := ⟨P.row m.sheet.labels.choose⟩
  have he : m.coeff * Nat.card (P.support m.Q.S) = (Nat.card P.Row : ℝ) := by
    simpa only [one_mul, Chart.coeff] using m.sheet.area v 1
  have hp : 0 < (Nat.card P.Row : ℝ) := by exact_mod_cast Nat.card_pos
  have ha : 0 ≤ (Nat.card (P.support m.Q.S) : ℝ) := Nat.cast_nonneg _
  have h := (pos_of_mul_pos_left (he.symm ▸ hp) ha)
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul, ← he]
  apply mul_le_mul_of_nonneg_left _ h.le
  rw [he]
  exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

namespace Scope

variable (p : Scope v P t H M)

lemma full {h : P.High} (hf : b.Full (P.set h)) :
    (p.wing h).chart.Full := by
  have hu := p.z.full_support (p.entry h) hf
  exact ⟨hu, (p.z.sheet (p.entry h)).fill v.phaseData_valid hu 1⟩

lemma mesh_count {h : P.High} (hc : ¬ P.Late h) : ((p.entry h).n : ℝ) = R t ^ 6 := by
  rw [p.critical_n hc, p.scale.dial.mesh_cast, p.scale.r]

def course {floor : ℝ} (deep : floor ≤ -T t) : Course v.phaseData P.board H floor where
  dial := p.scale.dial
  wing := p.wing
  wide := p.scale.wide
  coeff _ := coeff_bound v.phaseData_valid _
  floor_le h := deep.trans (p.scale.floor_le (p.entry h).upper)
  ready h := p.z.ready (p.entry h) p.scale
  late h hc := p.z.late (p.entry h) p.scale (p.valid.late_side h hc).1
  sharp h hc := p.z.sharp (p.entry h) p.scale (p.valid.critical_side h hc).1
    (p.mesh_count hc) (coeff_bound v.phaseData_valid _)
  match_critical _ _ hc hc' _ := p.early_match hc hc'
  match_late _ _ hl hl' _ := p.late_match hl hl'

end Scope
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
