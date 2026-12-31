module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IsLUB
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Optimizing full-rank prefixes in ultralimits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation

open Filter Topology

variable {I : Type} (U : UFrame I) [U.CI] {X : I → Type} [∀ i, Nonempty (X i)]

/-- Choose almost-full prefixes at nearly best limiting degree. At every
precision that degree has an affine upper support in terms of rank loss. -/
theorem optimize (r d : ∀ i, X i → ℝ) (hr : ∀ i x, 0 ≤ r i x)
    (hd : ∀ i x, d i x ≤ 0) (hb : ∃ b, ∀ᶠ i in U.f, ∃ x, r i x = 0 ∧ b ≤ d i x) :
    ∃ p : ∀ i, X i, Tendsto (fun i => r i (p i)) U.f (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U.f, ∀ x,
        d i x - t * (r i x - r i (p i)) ≤ d i (p i) + ε := by
  let S : Set ℝ := {c | ∀ δ : ℝ, 0 < δ → ∀ᶠ i in U.f, ∃ x, r i x < δ ∧ c ≤ d i x}
  have sn : S.Nonempty := by
    obtain ⟨b,h⟩ := hb
    refine ⟨b, fun δ hδ => h.mono ?_⟩
    rintro i ⟨x,hx,hx'⟩
    exact ⟨x,hx.trans_lt hδ,hx'⟩
  have sb : BddAbove S := by
    refine ⟨0, fun c hc => ?_⟩
    obtain ⟨i,x,_,hx⟩ := (hc 1 zero_lt_one).exists
    exact hx.trans (hd i x)
  let a := sSup S
  obtain ⟨u,hu,hpos,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨p,hp⟩ := U.saturation_nat
    (P := fun i n x => r i x < u n ∧ a - u n ≤ d i x) (by
      intro n
      obtain ⟨c,hc,h⟩ := exists_lt_of_lt_csSup sn
        (show a - u n < a from sub_lt_self _ (hpos n))
      filter_upwards [hc (u n) (hpos n)] with i ⟨x,hx,hx'⟩
      exact ⟨x, fun _ hk => ⟨hx.trans (hu hk), (sub_le_sub_left (hu hk).le a).trans
        (h.le.trans hx')⟩⟩)
  have hl : Tendsto (fun i => r i (p i)) U.f (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun _ =>
      hb.trans_le (hr ..), fun b hb => ?_⟩
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hb)).exists
    exact (hp n).mono fun _ h => h.1.trans hn
  refine ⟨p,hl,fun ε he => ?_⟩
  have h : a + ε / 3 ∉ S := fun hs => (le_csSup sb hs : _ ≤ a).not_gt (by linarith)
  unfold S at h
  rw [Set.mem_ofPred_eq, not_forall] at h
  obtain ⟨δ,h⟩ := h
  obtain ⟨hδ,hs⟩ := Classical.not_imp.mp h
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  let t := |a| / δ
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t, ?_⟩
  have hnear := (hl.const_mul t).eventually
    (gt_mem_nhds (show t * 0 < ε / 3 by linarith))
  filter_upwards [Ultrafilter.eventually_not.mpr hs, hp n, hnear] with i hi hp' hnear'
  intro x
  have hupp : d i x - t * r i x ≤ a + ε / 3 := by
    rcases lt_or_ge (r i x) δ with hr'|hr'
    · exact (sub_le_self _ (mul_nonneg ht (hr ..))).trans
        (le_of_not_ge fun h => hi ⟨x,hr',h⟩)
    · have h := mul_le_mul_of_nonneg_left hr' ht
      rw [show t * δ = |a| from div_mul_cancel₀ _ hδ.ne'] at h
      linarith only [h,hd i x,neg_le_abs a,he]
  change t * r i (p i) < ε / 3 at hnear'
  change u n < ε / 3 at hn
  linarith only [hp'.2,hnear',hupp,hn]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation
