module

public import OAI.NumberTheory.Langlands.Tensor.ESoft
public import OAI.NumberTheory.Langlands.Tensor.SoftBasic
public import OAI.Analysis.Langlands.WithBotToEReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Extended soft sums, including compatibility with finite soft sums -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

open Analysis.Langlands

open scoped ENNReal

variable {w : ℝ} {ι κ : Type*}

/-- Divide by the positive parameter, then exponentiate. -/
def emass (hw : 0 < w) : EReal ≃o ℝ≥0∞ :=
  have h : 0 < (w : EReal) := EReal.coe_pos.mpr hw
  let e : EReal ≃o EReal := {
    toFun x := x / w
    invFun x := w * x
    left_inv _ := EReal.mul_div_cancel (by simp) (by simp) h.ne'
    right_inv _ := (EReal.div_eq_iff (by simp) (by simp) h.ne').mpr (mul_comm _ _)
    map_rel_iff' := (EReal.strictMono_div_right_of_pos h (by simp)).le_iff_le
  }
  e.trans EReal.expOrderIso

theorem emass_apply (hw : 0 < w) (x) : emass hw x = EReal.exp (x / w) := rfl

theorem emass_esoft (hw : 0 < w) (f : ι → EReal) :
    emass hw (esoft w f) = ∑' i, emass hw (f i) := by
  rw [esoft, ite_eq_left hw]
  exact (emass hw).apply_symm_apply _

theorem esoft_nonpos (hw : w ≤ 0) (f : ι → EReal) :
    esoft w f = ⨆ i, f i :=
  ite_eq_right hw.not_gt

theorem esoft_mono_of_injective (w : ℝ) {f : ι → EReal} {g : κ → EReal}
    (e : ι → κ) (he : Function.Injective e) (h : ∀ i, f i ≤ g (e i)) :
    esoft w f ≤ esoft w g := by
  rcases le_or_gt w 0 with hw | hw
  · rw [esoft_nonpos hw, esoft_nonpos hw]
    exact iSup_le fun i => le_iSup_of_le _ (h i)
  rw [← (emass hw).le_iff_le, emass_esoft, emass_esoft]
  exact le_trans (ENNReal.tsum_le_tsum fun i => (emass hw).monotone (h i))
    (ENNReal.tsum_comp_le_tsum_of_injective he (fun y ↦ emass hw (g y)))

theorem esoft_mono {f g : ι → EReal} (h : ∀ i, f i ≤ g i) :
    esoft w f ≤ esoft w g :=
  esoft_mono_of_injective w id Function.injective_id h

theorem le_esoft (w : ℝ) (f : ι → EReal) (i) : f i ≤ esoft w f := by
  rcases le_or_gt w 0 with hw | hw
  · rw [esoft_nonpos hw]
    exact le_iSup f i
  rw [← (emass hw).le_iff_le, emass_esoft]
  exact ENNReal.le_tsum (f := fun j ↦ emass hw (f j)) i

theorem esoft_le_of_finite {f : ι → EReal} {x : EReal}
    (h : ∀ s : Finset ι, esoft w (fun i : s => f i) ≤ x) : esoft w f ≤ x := by
  rcases le_or_gt w 0 with hw | hw
  · rw [esoft_nonpos hw]
    refine iSup_le fun i => le_trans ?_ (h {i})
    exact le_esoft _ (fun i : ({i} : Finset ι) => f i) ⟨i, by simp⟩
  rw [← (emass hw).le_iff_le, emass_esoft, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_trans ?_ ((emass hw).monotone (h s))
  rw [emass_esoft, tsum_fintype]
  exact (s.sum_attach (fun i => emass hw (f i))).ge

theorem esoft_iSup (w : ℝ) {f : κ → ι → EReal} (h : Directed (· ≤ ·) f) :
    esoft w (fun i => ⨆ j, f j i) = ⨆ j, esoft w (f j) := by
  rcases le_or_gt w 0 with hw | hw
  · simp only [esoft_nonpos hw]
    exact iSup_comm
  apply (emass hw).injective
  simp only [emass_esoft, OrderIso.map_iSup, ENNReal.tsum_eq_iSup_sum]
  refine Eq.trans ?_ iSup_comm
  refine iSup_congr fun s => ENNReal.finsetSum_iSup fun a b => ?_
  obtain ⟨c, ha, hb⟩ := h a b
  exact ⟨c, fun i => ⟨(emass hw).monotone (ha i), (emass hw).monotone (hb i)⟩⟩

theorem esoft_iSup_choices (w : ℝ) {κ : ι → Type*} [∀ i, Nonempty (κ i)]
    (f : ∀ i, κ i → EReal) :
    esoft w (fun i => ⨆ j, f i j) = ⨆ j : ∀ i, κ i, esoft w (fun i => f i (j i)) := by
  classical
  have h : Directed (· ≤ ·) (fun j : ∀ i, κ i => fun i => f i (j i)) := by
    intro a b
    refine ⟨fun i => if f i (a i) ≤ f i (b i) then b i else a i, fun i => ?_, fun i => ?_⟩ <;> dsimp only
    · split <;> [assumption; exact le_rfl]
    · split <;> [exact le_rfl; exact le_of_not_ge ‹_›]
  rw [← esoft_iSup w h]
  congr 1
  funext i
  exact le_antisymm (iSup_le fun j =>
    le_iSup_of_le (Function.update (Classical.arbitrary _) i j) (by simp))
    (iSup_le fun j => le_iSup (f i) (j i))

theorem emass_wExtend (hw : 0 < w) (a) :
    emass hw (wExtend a) = ENNReal.ofReal (mass w a) := by
  cases a with
  | bot => simp [mass_bot hw.ne']
  | coe a =>
    rw [emass_apply, wExtend_coe, ← EReal.coe_div, mass, ← WithBot.coe_mul,
      inv_mul_eq_div, wexp_coe, EReal.exp_coe]

theorem wExtend_soft [Finite ι] (w : ℝ) (f : ι → WithBot ℝ) :
    wExtend (soft w f) = esoft w (fun i => wExtend (f i)) := by
  rcases le_or_gt w 0 with hw | hw
  · rw [soft_nonpos hw, esoft_nonpos hw, wExtend_iSup]
  let := Fintype.ofFinite ι
  apply (emass hw).injective
  rw [emass_wExtend, mass_soft hw, finsum_eq_sum_of_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mass_nonneg ..),
    emass_esoft, tsum_fintype]
  simp only [emass_wExtend]

end OAI.NumberTheory.Langlands.Tensor
