module

public import OAI.NumberTheory.Langlands.Meter.Read
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Meter.Cell
import OAI.NumberTheory.Langlands.Meter.Law

/-!
# Meters on corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open scoped Ac
open MeasureTheory

variable {C : Ac} [Abel C] [Measured C] {A B D : C}
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Intertwining of meters (sending corresponding cells). -/
def Follows (f : Mor A B) (m : Meter (Sb A) X) (n : Meter (Sb B) X) : Prop :=
  ∀ E, MeasurableSet E → f.Sends (m.cell E) (n.cell E)

/-- A whole corner. -/
structure On (f : Mor A B) (n : Meter (Sb B) X) (G : Set X) : Prop where
  monic : f.Monic
  meas : MeasurableSet G
  range : f.range = n.cell G

variable {f : Mor A B} {m : Meter (Sb A) X} {n : Meter (Sb B) X} {G : Set X}


namespace Follows

variable (h : Follows f m n)
include h

theorem pull (hf : f.Monic) {E} (he : MeasurableSet E) :
    f.pull (n.cell E) = m.cell E := by
  have hx : m.cell E ≤ f.pull (n.cell E) := h E he
  have hy : m.cell Eᶜ ≤ f.pull (n.cell Eᶜ) := h _ he.compl
  have hk : m.cell Eᶜ ⊓ f.pull (n.cell E) = ⊥ := by
    apply bot_unique
    apply (inf_le_inf_right _ hy).trans
    rw [← Mor.pull_inf, (n.cell_isCompl he).symm.inf_eq_bot, Mor.pull_bot, hf.ker]
  have eq := sup_inf_assoc_of_le (m.cell Eᶜ) hx
  rwa [hk, sup_bot_eq, (m.cell_isCompl he).sup_eq_top, top_inf_eq] at eq

theorem push (hf : f.Monic) {E} (he : MeasurableSet E) :
    f.push (m.cell E) = n.cell E ⊓ f.range := by
  rw [← h.pull hf he, Mor.push_pull]

theorem unique (hf : f.Monic) {m'} (k : Follows f m' n) : m = m' :=
  Meter.ext fun _ he => (h.pull hf he).symm.trans (k.pull hf he)

theorem map (g : X → Y) (hg : Measurable g) :
    Follows f (m.map g hg) (n.map g hg) := by
  intro E he
  rw [Meter.cell_map _ he, Meter.cell_map _ he]
  exact h _ (hg he)

theorem seq {g : Mor B D} {l} (k : Follows g n l) : Follows (f ≫ₐ g) m l :=
  fun E he _ hx => by rw [Mor.seq_apply]; exact k E he (h E he hx)

end Follows

namespace On

variable (h : On f n G)
include h


private theorem push_cell {E} (he : MeasurableSet E) :
    f.push (f.pull (n.cell E)) = n.cell (E ∩ G) := by
  rw [Mor.push_pull, h.range, n.cell_inter he h.meas]

/-- Whole big label restricted to the corner. -/
def sub : Meter (Sb A) X where
  cell E := f.pull (n.cell E)
  cell_empty := by rw [Meter.cell_empty, Mor.pull_bot, h.monic.ker]
  cell_univ := by rw [Meter.cell_univ, Mor.pull_top]
  cell_inter he hg := by rw [n.cell_inter he hg, Mor.pull_inf]
  cell_union he hg := by
    apply h.monic.push_injective
    rw [Mor.push_sup, h.push_cell (he.union hg), h.push_cell he, h.push_cell hg,
      Set.union_inter_distrib_right,
      n.cell_union (he.inter h.meas) (hg.inter h.meas)]
  cell_not_meas he := by rw [n.cell_not_meas he, Mor.pull_bot, h.monic.ker]
  measure := n.measure.restrict G
  measure_apply he := by
    rw [Measure.restrict_apply he, n.measure_apply (he.inter h.meas),
      ← h.push_cell he, Sb.rk_bot, Sb.rk_bot, Sb.rk_eq, Length.sb_push_monic _ h.monic]
    rfl

theorem follows : Follows f h.sub n := fun _ _ _ hx => hx

theorem measure_sub : h.sub.measure = n.measure.restrict G := rfl


theorem law_sub : h.sub.law = (n.law G)⁻¹ • n.law.restrict G := by
  rw [Meter.law, h.measure_sub, Measure.restrict_apply_univ]
  by_cases h0 : n.measure Set.univ = 0
  · have he := Measure.measure_univ_eq_zero.mp h0
    simp [Meter.law, he]
  rw [← n.smul_law, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_smul, smul_smul, ENNReal.mul_inv, mul_comm _ (n.law G)⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), mul_one]
  · exact Or.inl h0
  · exact Or.inl (measure_ne_top _ _)

/-- The corner reads any meter intertwining a reading upstairs. -/
theorem read {l k} {p : X → Y} (hi : Follows f l k) (hk : n.Read k p) :
    h.sub.Read l p :=
  ⟨hk.measurable, (hk.map_eq ▸ h.follows.map p hk.measurable).unique h.monic hi⟩

end On
end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas
