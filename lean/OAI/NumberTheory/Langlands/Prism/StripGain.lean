module

public import OAI.NumberTheory.Langlands.Prism.Overlap
public import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Lower bounds for gap gain by strips

An income curve whose increase is bounded above via left endpoints,
while strip placement supplies local rank increases by right endpoints.
No regularity assumptions needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (P : Prism L o)

lemma gain_of_strips {h : ℝ} (hh : 0 ≤ h) {z : X} {u : L}
    {income slope : ℝ → ℝ}
    (hi : ∀ {s t}, 0 ≤ s → s < t → t ≤ h →
      income t - income s ≤ (t-s) * slope s)
    (hz : ∀ t, 0 < t → t ≤ h → ∃ v, slope t ≤ rk v - rk u ∧ P.strip 0 t v ≤ z) :
    income h - income 0 ≤ gap z (P.strip 0 h u) := by
  let F (s : ℝ) := rk (z ⊓ shift o s) - s * rk u - income s
  have hf : F 0 ≤ F h := by
    apply le_of_costed_drop F slope hh
    intro s t hs hst ht
    obtain ⟨v,hv,hz⟩ := hz t (hs.trans_lt hst) ht
    have hz' : P.strip 0 t v ≤ z ⊓ shift o t :=
      le_inf hz (P.strip_le (hs.trans hst.le) _)
    have hg : gap (P.strip 0 t v) (shift o s) ≤ gap (z ⊓ shift o t) (shift o s) :=
      gap_mono_left hz' _
    rw [gap,gap,P.inf_strip_right hs hst.le, P.rk_strip hs,
        P.rk_strip (hs.trans hst.le), inf_assoc,
        inf_eq_right.mpr (shift_mono_right o hst.le)] at hg
    unfold F
    linarith only [hg, hi hs hst ht, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hst.le)]
  unfold F at hf
  have ht := gap_triangle z (P.strip 0 h u) (shift o 0)
  unfold gap at ht ⊢
  rw [inf_eq_right.mpr (P.le_strip ..), P.rk_strip hh] at ht
  linarith only [hf,ht,rk_mono (show z ⊓ shift o h ≤ z from inf_le_left)]

lemma strip_sup_of_zero {t : ℝ} (ht : 0 < t) {u v : L}
    (hov : P.overlap ⟨t,ht⟩ u v = 0) :
    P.strip 0 t (u ⊔ v) = P.strip 0 t u ⊔ P.strip 0 t v := by
  change P.strip 0 (⟨t,ht⟩ : PosReal) _ =
    P.strip 0 (⟨t,ht⟩ : PosReal) _ ⊔ P.strip 0 (⟨t,ht⟩ : PosReal) _
  rw [strip_zero,strip_zero,strip_zero,(overlap_zero_iff_sup _).mp hov]
  rfl

/-- Displaying strips, up to an error gap. -/
lemma strip_witness {h : ℝ} (hh : 0 ≤ h) {z ref : X} {u v : L}
    (hle : u ≤ v) (hr : P.strip 0 h u ≤ ref) {income slope : ℝ → ℝ}
    (hi : ∀ {s t}, 0 ≤ s → s < t → t ≤ h →
      income t - income s ≤ (t-s) * slope s)
    (hz : ∀ t (ht : 0 < t), t ≤ h → ∃ b ≤ v, slope t ≤ rk (u ⊔ b) - rk u ∧
      P.overlap ⟨t,ht⟩ u b = 0 ∧ P.strip 0 t b ≤ z) :
    ∃ q ≤ P.strip 0 h v, income h - income 0 ≤ gap q (P.strip 0 h u) ∧
      gap q ref ≤ gap z ref := by
  refine ⟨P.strip 0 h v ⊓ (z ⊔ ref), inf_le_left, P.gain_of_strips hh hi ?_, ?_⟩
  · intro t ht hh
    obtain ⟨b,hb,hg,ho,hz⟩ := hz t ht hh
    refine ⟨_,hg,le_inf ((P.strip_mono 0 t (sup_le hle hb)).trans (P.strip_mono_right _ hh _)) ?_⟩
    rw [P.strip_sup_of_zero ht ho]
    exact sup_le ((P.strip_mono_right _ hh _).trans (hr.trans le_sup_right)) (hz.trans le_sup_left)
  · refine (gap_mono_left inf_le_right _).trans_eq ?_
    rw [gap_eq,gap_eq,sup_assoc,sup_idem]

end OAI.NumberTheory.Langlands.Prism
