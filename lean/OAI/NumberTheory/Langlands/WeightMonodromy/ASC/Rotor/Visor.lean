module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Mist
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Clipping a Lovász integral in a misty frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open Langlands

open Set _root_.MeasureTheory

variable {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N]

private theorem layerClip (D : Degree N) (F : Score N) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    D.layer (F.clip (-r) r) t = (Ioc (-r) r).indicator (D.layer F) t := by
  rw [Degree.layer, Score.ge_clip]
  rcases le_or_gt t (-r) with h|h
  · rw [ite_eq_left h, ite_eq_left (h.trans (neg_nonpos.mpr hr)),
      ← D.coe_total, ← EReal.coe_sub, sub_self, EReal.coe_zero,
      indicator_of_notMem (fun ht => h.not_gt ht.1)]
  rw [ite_eq_right h.not_ge]
  rcases le_or_gt t r with h'|h'
  · rw [ite_eq_left h', indicator_of_mem (show t ∈ Ioc (-r) r from ⟨h,h'⟩)]
    rfl
  rw [ite_eq_right h'.not_ge, D.bot, ite_eq_right (hr.trans_lt h').not_ge, sub_zero,
    indicator_of_notMem (fun ht => h'.not_ge ht.2)]

/-- Accounting identity. -/
theorem d_clip (D : Degree N) (F : Score N) {r : ℝ} (hr : 0 ≤ r) :
    D.lovasz (F.clip (-r) r) + ↑(r * D.total) =
      eIntegral (volume.restrict (Ioc (-r) r)) (fun t => D (F.ge t)) := by
  let g := (Ioc (-r) 0).indicator (fun _ => D.total)
  have gi : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have ig : ∫ t, g t = r * D.total := by
    unfold g
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
    rw [zero_sub, neg_neg, max_eq_left hr]
  rw [← ig, Degree.lovasz, ← eIntegral_coe gi, ← eIntegral_add
      (D.admissible_of_bounded (F.bounded_clip ..)) gi.upperIntegrable,
    ← eIntegral_indicator measurableSet_Ioc]
  congr 1
  funext t
  rw [layerClip D F hr]
  by_cases h : t ∈ Ioc (-r) r
  · rw [indicator_of_mem h, indicator_of_mem h, Degree.layer]
    by_cases ht : t ≤ 0
    · rw [ite_eq_left ht, ← D.coe_total, 
        show g t = D.total from indicator_of_mem (show t ∈ Ioc (-r) 0 from ⟨h.1, ht⟩) _]
      exact EReal.sub_add_cancel
    · have hn : t ∉ Ioc (-r) 0 := fun k => ht k.2
      rw [ite_eq_right ht, show g t = 0 from indicator_of_notMem hn _, EReal.coe_zero, sub_zero, add_zero]
  have hn : t ∉ Ioc (-r) 0 := fun k => h ⟨k.1, k.2.trans hr⟩
  rw [indicator_of_notMem h, indicator_of_notMem h,
    show g t = 0 from indicator_of_notMem hn _, EReal.coe_zero, add_zero]

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]

/-- Clipping debt is paid by negative-layer coverage. The profile tail loss
`e` is on the whole line (only negative arguments are charged). -/
theorem visor (P : IndepPair L M N)
    {ι : Type*} [Finite ι] {b : ι → L} (cover : (⨆ i, b i) = ⊤)
    (m : rk (⊤ : M) = 1) (D : Degree N) (nonpos : ∀ y, D y ≤ 0)
    (cyl : ∀ t, ∃ a, D.hn.ge t = P.left a)
    {e : ℝ → ℝ} (ei : Integrable e) (ep : ∀ t, 0 ≤ e t)
    (F : Score N)
    (hy : ∀ t, t ≤ 0 → ∀ i, ∃ x : M, 1 - e t ≤ rk x ∧ P.rect (b i) x ≤ F.ge t)
    {r : ℝ} (hr : 0 ≤ r) :
    D.lovasz F ≤ D.lovasz (F.clip (-r) r) + ↑((∫ t, e t) * -D.total) := by
  rw [← integral_mul_const, ← eIntegral_coe (ei.mul_const _), Degree.lovasz,
    Degree.lovasz, ← eIntegral_add
      (D.admissible_of_bounded (F.bounded_clip ..)) (ei.mul_const _).upperIntegrable]
  apply eIntegral_mono
  intro t
  have en : 0 ≤ e t * -D.total :=
    mul_nonneg (ep t) (neg_nonneg.mpr (EReal.coe_nonpos.mp (by simpa using nonpos ⊤)))
  dsimp only
  rw [layerClip D F hr]
  by_cases h : t ∈ Ioc (-r) r
  · rw [indicator_of_mem h]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr en)
  rw [indicator_of_notMem h, zero_add, Degree.layer]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht, ← D.coe_total]
    rw [sub_eq_add_neg]
    refine (add_le_add (mist P cover m D nonpos cyl (hy t ht)) le_rfl).trans ?_
    rw [← sub_eq_add_neg, ← EReal.coe_sub, sub_mul, one_mul, sub_right_comm, sub_self, zero_sub, mul_neg]
  rw [ite_eq_right ht, sub_zero]
  exact (nonpos _).trans (EReal.coe_nonneg.mpr en)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
