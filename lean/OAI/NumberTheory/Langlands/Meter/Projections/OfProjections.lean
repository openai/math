module

public import OAI.NumberTheory.Langlands.Meter.Proj
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AcProjectors

/-!
# Building a meter directly from projectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Meter

open scoped Ac
open MeasureTheory Set

variable {C : Ac} [Abel C] [Measured C] {X : C} {S : Type*} [MeasurableSpace S]

structure Projections (p : Set S → Mor X X) (μ : Measure S) : Prop where
  compl {E} : MeasurableSet E → p Eᶜ = aid _ - p E
  inter {E F} : MeasurableSet E → MeasurableSet F → p (E ∩ F) = p E ≫ₐ p F
  rank {E} : MeasurableSet E → rk (p E).range = μ.real E

namespace Projections

variable {p : Set S → Mor X X} {μ : Measure S} (h : Projections p μ) {E F : Set S}
include h

theorem idem (hE : MeasurableSet E) : (p E).Idem := by
  unfold Mor.Idem
  rw [← h.inter hE hE, inter_self]

theorem empty : p ∅ = 0 := by
  have := h.inter .empty (.compl .empty)
  rwa [empty_inter, h.compl .empty, Mor.seq_sub, Mor.seq_aid, (h.idem .empty).eq, sub_self] at this

theorem univ : p Set.univ = aid _ := by rw [← compl_empty, h.compl .empty, h.empty, sub_zero]

theorem comm (hE : MeasurableSet E) (hF : MeasurableSet F) :
    p E ≫ₐ p F = p F ≫ₐ p E := by rw [← h.inter hE hF, ← h.inter hF hE, inter_comm]

theorem range (hE : MeasurableSet E) : (p E).range = (p Eᶜ).ker := by
  rw [h.compl hE, (h.idem hE).ker_compl]

variable [IsFiniteMeasure μ]

def meter (h : Projections p μ) : Meter (Sb X) S :=
  ofCell (fun E => (p E).range) μ
    (by rw [h.empty]; simp) (by rw [h.univ]; simp)
    (by
      intro _ _ a b
      rw [h.inter a b, (h.idem a).range_seq (h.idem b) (h.comm a b)])
    (by
      intro _ _ a b
      rw [h.range (a.union b), h.range a, h.range b,
        compl_union, h.inter a.compl b.compl,
        (h.idem a.compl).ker_seq (h.idem b.compl) (h.comm a.compl b.compl)])
    (by
      intro _ a
      rw [h.rank a, Sb.rk_bot, sub_zero, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)])

theorem cell (hE : MeasurableSet E) :
    h.meter.cell E = (p E).range := cell_ofCell hE

theorem measure : h.meter.measure = μ := rfl

theorem proj (hE : MeasurableSet E) : h.meter.proj E = p E :=
  h.meter.proj_eq_of_range hE _ (cell h hE).ge (by rw [cell h hE.compl, h.compl hE])

end Projections

end OAI.NumberTheory.Langlands.Meter
