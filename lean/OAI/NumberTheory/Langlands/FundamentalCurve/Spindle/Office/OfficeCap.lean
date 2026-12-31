module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeFuel
import OAI.NumberTheory.Langlands.FuelProfit

/-!
# Tight monetary cap from small energy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open MeasureTheory Filter Topology
open scoped ENNReal
namespace Office
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : Office L}

lemma cap (h : p.Raw) (hf : p.fuel' ≠ ∞) {t : ℝ} (ht : 0 < t) {x} (hx : p.reg x) :
    p.d x ≤ p.fuel'.toReal / t + t * rk (⊤ : L) := by
  suffices rawProfit p.reg p.d t * t ≤ p.fuel'.toReal from
    (sub_le_iff_le_add.mp ((h.net_le hx t).trans ((le_div_iff₀ ht).mpr this))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rk_mono le_top) ht.le))
  apply (ENNReal.ofReal_le_iff_le_toReal hf).mp
  let v := rawProfit p.reg p.d t
  let k := fuelKernel p.reg p.d
  calc
    _ = ∫⁻ _ : ℝ in Set.Ioc 0 t, ENNReal.ofReal v := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,
        ENNReal.ofReal_mul (h.profit_nonneg t)]
    _ ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (k s) := by
      refine setLIntegral_mono' measurableSet_Ioc (fun s hs => ENNReal.ofReal_le_ofReal ?_)
      unfold k; rw [IsRaw.kernel_pos hs.1]
      exact h.profit_anti hs.2
    _ ≤ ∫⁻ s, ENNReal.ofReal (k s) := setLIntegral_le_lintegral ..
    _ ≤ _ := le_mul_of_one_le_left' (by norm_num)

lemma clear {I : Type*} {l : Filter I} {u : I → ℝ} (h : Tendsto u l (𝓝 0))
    (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in l, u i / t + t*c ≤ ε := by
  have e : ContinuousWithinAt (fun t => t*c) (Set.Ioi (0 : ℝ)) 0 := by fun_prop
  obtain ⟨t,ht,q⟩ := (eventually_mem_nhdsWithin.and (e.eventually (gt_mem_nhds
    (show 0*c < ε by simpa)))).exists
  exact ⟨t,ht,((h.div_const t).add_const (t*c)).eventually
    (ge_mem_nhds (by simpa using (q : t*c < ε)))⟩

end Office

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
