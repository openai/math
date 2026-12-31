module

public import OAI.NumberTheory.Langlands.RankedMoments
public import OAI.NumberTheory.Langlands.SliceLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pairing one score with a cut
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Grid.Realizes

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω L}
  {F : Score L} {f : Ω → ℝ} (rf : D.Realizes F f) {s : Set Ω} (hs : UpperEvent s)
include rf hs

theorem cutLaw :
    F.cutLaw (D.cut s) = (D.law.restrict s).map f := by
  apply Score.cutLaw_eq
  intro t
  rw [measureReal_def, Measure.map_apply rf.meas measurableSet_Ici,
    Measure.restrict_apply (measurableSet_Ici.preimage rf.meas)]
  rw [← rf.cut_ge, ← D.cut_inter (rf.event_ge _) hs, D.rk_cut ((rf.event_ge _).inter hs)]
  rfl

theorem integral_cutLaw :
    ∫ x, x ∂(F.cutLaw (D.cut s)) = ∫ ω in s, f ω ∂D.law := by
  rw [rf.cutLaw hs]
  exact integral_map rf.meas.aemeasurable measurable_id.aestronglyMeasurable

theorem pair_ind :
    F.pair (.ind (D.cut s)) = ∫ ω in s, f ω ∂D.law := by
  rw [rf.pair (D.realizes_ind hs), ← integral_indicator hs.meas]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx]

end Grid.Realizes

namespace Score

theorem pair_ind (F : Score L) (x : L) :
    F.pair (.ind x) = ∫ t, t ∂(F.cutLaw x) := by
  have rf := F.realizes_fst (ind x)
  have rg := F.realizes_snd (ind x)
  have h := (rf.pair_ind (rg.event_ge 1)).trans (rf.integral_cutLaw (rg.event_ge 1)).symm
  simpa [rg.cut_ge, not_le.mpr (zero_lt_one (α := ℝ))] using h

theorem pair_ind_eq_mean (F : Score L) (x : L) :
    F.pair (.ind x) = (F.slice (bot_le (a := x))).mean := F.pair_ind x

theorem mean_slice {F : Score L} (hf : F.L1) {a b : L} (h : a ≤ b) :
    (F.slice h).mean = F.pair (.ind b) - F.pair (.ind a) := by
  rw [pair_ind, pair_ind, F.cutLaw_slice h,
    integral_add_measure (hf.integrable_cutLaw _) (hf.slice h), add_sub_cancel_left]
  rfl

@[simp] theorem pair_ind_bot (F : Score L) : F.pair (.ind ⊥) = 0 := by
  simp [pair_ind]

@[simp] theorem pair_ind_top (F : Score L) : F.pair (.ind ⊤) = F.mean := by
  simp [pair_ind, mean]

@[simp] theorem mean_ind (x : L) : (ind x).mean = rk x := by
  have rf := (ind x).realizes
  have hs := rf.event_ge 1
  have e := (((ind x).grid).realizes_constant 1).pair_ind hs
  rw [constant_pair, one_mul, setIntegral_const, smul_eq_mul, mul_one,
    ← Grid.rk_cut _ hs, rf.cut_ge] at e
  simpa [not_le.mpr (zero_lt_one (α := ℝ))] using e

@[simp] theorem slice_ind (x : L) {a b : L} (h : a ≤ b) :
    (ind x).slice h = ind (RankIcc.cut h x) := by
  apply Score.ext
  funext t
  simp only [ge_slice, ge_ind]
  split_ifs <;> apply RankIcc.ext <;> simp [sup_eq_left.mpr h]

@[simp] theorem ind_pair_ind (x y : L) : (ind x).pair (ind y) = rk (x ⊓ y) := by
  simp [pair_ind_eq_mean, RankIcc.rk_cut]

end OAI.NumberTheory.Langlands.Score
