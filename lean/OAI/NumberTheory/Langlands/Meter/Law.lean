module

public import OAI.NumberTheory.Langlands.Meter.Cell
public import OAI.NumberTheory.Langlands.Meter.Push

/-!
# Probability normalization of a label's measure
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  (m : Meter α S)

instance [Subsingleton α] : Subsingleton (Meter α S) where
  allEq _ _ := ext fun _ _ ↦ Subsingleton.elim _ _

theorem measure_zero [Subsingleton α] : m.measure = 0 :=
  Measure.measure_univ_eq_zero.mp ((m.cell_eq_bot_iff .univ).mp (Subsingleton.elim _ _))

theorem law_zero [Subsingleton α] : m.law = 0 := by rw [law, measure_zero, smul_zero]

theorem measure_univ_pos [Nontrivial α] : 0 < m.measure univ := by
  rw [measure_univ, ENNReal.ofReal_pos, sub_pos]
  exact rk_strictMono bot_lt_top

instance [Nontrivial α] : NeZero m.measure :=
  ⟨fun h ↦ m.measure_univ_pos.ne' (Measure.measure_univ_eq_zero.mpr h)⟩

instance [Nontrivial α] : IsProbabilityMeasure m.law where
  measure_univ := ENNReal.inv_mul_cancel m.measure_univ_pos.ne' (measure_ne_top _ _)

instance : IsZeroOrProbabilityMeasure m.law where
  measure_univ := by
    rcases subsingleton_or_nontrivial α with h|h
    · exact .inl (Measure.measure_univ_eq_zero.mpr m.law_zero)
    · exact .inr MeasureTheory.measure_univ

theorem ae_law : ae m.law = ae m.measure :=
  Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) _

theorem smul_law : m.measure univ • m.law = m.measure := by
  rcases subsingleton_or_nontrivial α with h|h
  · rw [law_zero, smul_zero, measure_zero]
  rw [law, smul_smul, ENNReal.mul_inv_cancel m.measure_univ_pos.ne' (measure_ne_top _ _), one_smul]

theorem measureReal_eq_mul_law (s) :
    m.measure.real s = (rk (⊤ : α) - rk (⊥ : α)) * m.law.real s := by
  calc
    _ = m.measure.real univ * m.law.real s := by
      conv_lhs => rw [← smul_law]
      rw [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
      rfl
    _ = _ := by rw [measureReal_apply _ .univ, cell_univ]

@[simp] theorem law_map (f : S → T) (hf : Measurable f) : (m.map f hf).law = m.law.map f := by
  rw [law, law, measure_univ, measure_univ, measure_map,
    Measure.map_smul _ hf.aemeasurable]

theorem law_push {f : RankHom α β} (hf : 0 < f.scale) : (m.push f).law = m.law := by
  have h : ENNReal.ofReal f.scale ≠ 0 := (ENNReal.ofReal_pos.mpr hf).ne'
  rw [law, law, measure_push, smul_smul, Measure.smul_apply, smul_eq_mul,
    mul_comm _ (m.measure univ), ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr h), mul_assoc,
    ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top, mul_one]

variable (α) in
@[simp] theorem law_const [Nontrivial α] (x : S) : (const α x).law = Measure.dirac x := by
  rw [law, measure_const, ← measure_univ (const α x)]
  rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ x), smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (measure_univ_pos _).ne' (measure_ne_top _ _), one_smul]

end OAI.NumberTheory.Langlands.Meter
