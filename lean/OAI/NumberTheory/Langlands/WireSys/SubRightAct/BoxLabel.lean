module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel
public import OAI.NumberTheory.Langlands.Profile.Basic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# A regular label from the kernel profiles

At width chosen to give a wire of normalized mass one, the kernel
cuts on the complements of the label events in a single box give
the cells. This uses just translation, intersection, and ranks.
-/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open MeasureTheory.Langlands

noncomputable section

open Set TimeGroup _root_.MeasureTheory
open scoped NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private def interval : Set (Multiplicative ℝ) := (Icc 0 1 : Set ℝ)

private theorem interval_compact : IsCompact interval :=
  show IsCompact (Icc (0 : ℝ) 1) from isCompact_Icc

private theorem volume_interval : volume interval = 1 := by
  change volume (Icc (0 : ℝ) 1) = _
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

section

variable (b : ℝ≥0)

private def box {D : Set G} (h : MeasurableSet D) : Profile G :=
  Profile.strip (interval_compact.measurableSet.prod h.compl)
    (by rw [closure_prod_eq]; exact interval_compact.closure.prod (isClosed_closure.isCompact))
    b

private theorem box_mass {D : Set G} (h : MeasurableSet D) :
    (box b h).mass = (1 - (haarProb G).real D) * b := by
  rw [box, Profile.mass_strip, kappa, Measure.real, Measure.prod_prod, volume_interval, one_mul,
    ← Measure.real, measureReal_compl h, probReal_univ]

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] in
private theorem box_inter {D E : Set G} (h : MeasurableSet D) (k : MeasurableSet E) :
    box b (h.inter k) = box b h ⊔ box b k := by
  classical
  ext ⟨x, g⟩
  by_cases hx : x ∈ interval
  · by_cases hd : g ∈ D <;> by_cases he : g ∈ E <;> simp [box, indicator, hx, hd, he]
  · simp [box, indicator, hx]

omit [CompactSpace G] in
private theorem meas_shift (g : G) {D : Set G} :
    MeasurableSet ((· * g⁻¹) ⁻¹' D) ↔ MeasurableSet D :=
  (Homeomorph.mulRight g⁻¹).toMeasurableEquiv.measurableSet_preimage

private theorem box_right {D : Set G} (h : MeasurableSet D) (g : G) :
    (box b h).right (1,g) = box b ((meas_shift g).mpr h) := by
  classical
  ext ⟨x, y⟩
  simp [box, indicator]

end

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

public theorem regular_of_profiles (a : S.SubRightAct G)
    (hx : S.mass X = 1)
    (k : Profile G → S.pred X) (b : ℝ) (hb : 0 < b)
    (hr : ∀ f, rk (k f) = b⁻¹ * max (b - f.mass) 0)
    (hi : ∀ f f', k (f ⊔ f') = k f ⊓ k f')
    (hm : ∀ f, a.sub.mem (k f))
    (ha : ∀ g f, a.eval g (k f) = k (f.right (1,g))) :
    ∃ m : S.Label X G, m.measure = haarProb G ∧ a.RegularLabel m := by
  classical
  let c (D : Set G) := if h : MeasurableSet D then k (box (NNReal.mk b hb.le) h) else ⊥
  have cr {D} (h : MeasurableSet D) : rk (c D) = (haarProb G).real D := by
    dsimp only [c]
    rw [dite_eq_left h, hr, box_mass, NNReal.coe_mk, sub_mul, one_mul, sub_sub_cancel,
      max_eq_left (mul_nonneg measureReal_nonneg hb.le), mul_comm _ b, inv_mul_cancel_left₀ hb.ne']
  have ci {D E} (hd : MeasurableSet D) (he : MeasurableSet E) : c (D ∩ E) = c D ⊓ c E := by
    dsimp only [c]
    rw [dite_eq_left hd, dite_eq_left he, dite_eq_left (hd.inter he), box_inter, hi]
  have cm {D E} (hd : MeasurableSet D) (he : MeasurableSet E) (h : D ⊆ E) : c D ≤ c E := by
    rw [← inf_eq_left, ← ci hd he, inter_eq_self_of_subset_left h]
  let m : S.Label X G := {
    cell := c
    measure := haarProb G
    cell_empty := (eq_of_le_of_rk_ge bot_le
      (by rw [cr .empty, measureReal_empty, S.rk_bot])).symm
    cell_univ := eq_of_le_of_rk_ge le_top
      (by rw [cr .univ, probReal_univ]; exact hx.le)
    cell_inter := ci
    cell_union := by
      intro D E hd he
      refine (eq_of_le_of_rk_ge (sup_le (cm hd (hd.union he) subset_union_left)
        (cm he (hd.union he) subset_union_right)) ?_).symm
      rw [← add_le_add_iff_right (rk (c D ⊓ c E)), rk_sup_add_rk_inf, ← ci hd he,
        cr (hd.union he), cr (hd.inter he), cr hd, cr he, measureReal_union_add_inter he]
    cell_not_meas := fun h => dite_eq_right h
    measure_apply := by
      intro D h
      rw [cr h, S.rk_bot, sub_zero, ofReal_measureReal]
  }
  refine ⟨m, rfl, ⟨by rw [hx]; exact zero_lt_one, ?_, ?_⟩⟩
  · intro D
    change a.sub.mem (c D)
    dsimp only [c]
    split
    · exact hm _
    · exact a.sub.bot
  · intro g D
    change a.eval g (c D) = c _
    dsimp only [c]
    by_cases h : MeasurableSet D
    · rw [dite_eq_left h, dite_eq_left ((meas_shift g).mpr h), ha, box_right]
    · rw [dite_eq_right h, dite_eq_right (mt (meas_shift g).mp h), a.eval_bot]

end

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
