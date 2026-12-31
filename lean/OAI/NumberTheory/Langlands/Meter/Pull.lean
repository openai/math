module

public import OAI.NumberTheory.Langlands.Meter.Push

/-! Pulling back a label given preimages of its cells. -/

public section

namespace OAI.NumberTheory.Langlands.Meter
open MeasureTheory Set

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {S : Type*} [MeasurableSpace S] {f : RankHom α β} {m : Meter β S}

theorem exists_push (hf : 0 < f.scale)
    (hm : ∀ s, MeasurableSet s → m.cell s ∈ range f) :
    ∃ n : Meter α S, n.push f = m := by
  have hc (s) : ∃ x, f x = m.cell s := by
    by_cases h : MeasurableSet s
    · exact hm s h
    · exact ⟨⊥, by rw [m.cell_not_meas h, map_bot]⟩
  choose c hc using hc
  let n : Meter α S :=
    { cell := c
      measure := ENNReal.ofReal (f.scale)⁻¹ • m.measure
      cell_empty := f.injective hf (by simp [hc])
      cell_univ := f.injective hf (by simp [hc])
      cell_inter hs ht := f.injective hf (by rw [map_inf, hc, hc, hc, m.cell_inter hs ht])
      cell_union hs ht := f.injective hf (by rw [map_sup, hc, hc, hc, m.cell_union hs ht])
      cell_not_meas hs := f.injective hf (by rw [map_bot, hc, m.cell_not_meas hs])
      measure_apply hs := by
        rw [Measure.smul_apply, smul_eq_mul, m.measure_apply hs,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hf.le), ← hc, ← map_bot f.toBoundedLatticeHom,
          f.rk_apply, f.rk_apply, ← mul_sub, inv_mul_cancel_left₀ hf.ne'] }
  exact ⟨n, ext fun s _ ↦ hc s⟩

end OAI.NumberTheory.Langlands.Meter
