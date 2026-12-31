module

public import OAI.NumberTheory.Langlands.Prism.Prism
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# One-sided limits of solar generators
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {α : Type*} [Lattice α] [Ranked α]
  {ι : Type*} {l : Filter ι} {y : ι → α} {x z : α}

/-- Asymptotically below (fixed left argument). -/
def Fades (l : Filter ι) (x : α) (y : ι → α) : Prop :=
  Tendsto (fun i => gap x (y i)) l (𝓝 0)

namespace Fades

open Combinatorics.Langlands

lemma of_eventually (h : ∀ᶠ i in l, x ≤ y i) : Fades l x y :=
  tendsto_const_nhds.congr' (by filter_upwards [h] with _ hi; exact (gap_eq_zero.mpr hi).symm)

lemma mono (h : Fades l x y) (hz : z ≤ x) : Fades l z y :=
  squeeze_zero (fun _ => gap_nonneg ..) (fun _ => gap_mono_left hz _) h

lemma sup (hx : Fades l x y) (hz : Fades l z y) : Fades l (x ⊔ z) y := by
  have h := Tendsto.add hx hz
  rw [add_zero] at h
  exact squeeze_zero (fun _ => gap_nonneg ..) (fun _ => gap_sup₂_left ..) h

lemma of_approx (h : ∀ ε > 0, ∃ z, Fades l z y ∧ gap x z < ε) : Fades l x y := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (gap_nonneg ..), fun a ha => ?_⟩
  obtain ⟨z,hz,he⟩ := h a ha
  filter_upwards [tendsto_order.mp hz |>.2 _ (sub_pos.mpr he)] with i hi
  exact (gap_triangle x z (y i)).trans_lt ((lt_sub_iff_add_lt').mp hi)

open scoped RankMetric
lemma of_lub [RankCC α] {s : Set α} (hs : IsLUB s x)
    (h : ∀ a ∈ s, Fades l a y) : Fades l x y := by
  rcases s.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · exact of_eventually (Eventually.of_forall fun _ => hs.2 (by simp [he]))
  let S := {z | Fades l z y ∧ z ≤ x}
  have hS : IsLUB S x := ⟨fun _ hz => hz.2, fun _ hb =>
    hs.2 (fun _ hz => hb ⟨h _ hz,hs.1 hz⟩)⟩
  let : Nonempty S := ⟨a,h _ ha,hs.1 ha⟩
  have hd : DirectedOn (· ≤ ·) S :=
    fun _ hz _ hb => ⟨_,⟨hz.1.sup hb.1, sup_le hz.2 hb.2⟩,le_sup_left,le_sup_right⟩
  have := hd.isDirectedOrder
  let := Ranked.metricSpace α
  have hs := SupConvergenceClass.tendsto_coe_atTop_isLUB x S hS
  have hg := (continuous_gap.tendsto (x,x)).comp (tendsto_const_nhds.prodMk_nhds hs)
  refine of_approx fun ε hε => ?_
  obtain ⟨z,hz⟩ := (tendsto_order.mp hg |>.2 ε (by simpa)).exists
  exact ⟨z.1,z.2.1,hz⟩

lemma iSup {β : Sort*} {L : Type*} [CompleteLattice L] [Ranked L] [RankCC L]
    {f : β → L} {y : ι → L} (h : ∀ b, Fades l (f b) y) :
    Fades l (⨆ b, f b) y :=
  of_lub isLUB_iSup (by rintro _ ⟨b,rfl⟩; exact h b)

end Fades

variable [BT α]

lemma Fades.tendsto_bt [MetricSpace α] [BTMetric α] (h : Fades l x y)
    {a b : α} (hx : x ∈ Set.Icc a b) (hy : ∀ᶠ i in l, y i ∈ Set.Icc a b)
    (hr : ∀ᶠ i in l, rk (y i) ≤ rk x) :
    Tendsto y l (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    ((BTMetric.tendsto_dist_iff_of_mem_Icc hy (Eventually.of_forall fun _ => hx)).mpr ?_)
  have h := Tendsto.add h h
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => rdist_nonneg ..) ?_ h
  filter_upwards [hr] with i hi
  change gap (y i) x + _ ≤ _ + _
  apply add_le_add _ le_rfl
  rw [gap, gap, inf_comm]
  exact sub_le_sub hi le_rfl

namespace Prism

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {o : α} (P : Prism L o)

omit [CutOK L] in
lemma gap_strips {a b : ℝ} (h : a ≤ b) (u v : L) :
    gap (P.strip a b u) (P.strip a b v) ≤ (b-a) * gap u v := by
  rw [gap]
  refine (sub_le_sub_left (rk_mono (le_inf (P.strip_mono a b (inf_le_left (b:=v)))
    (P.strip_mono a b inf_le_right))) _).trans_eq ?_
  rw [P.rk_strip h, P.rk_strip h, gap]
  ring

/-- Test on generators at levels strictly inside the cap. -/
lemma fades_send [RankCC α]
    {f : Score L} {T : ℝ} (hf : f.InRange 0 T)
    (ho : ∀ᶠ i in l, o ≤ y i)
    (h : ∀ s ∈ Set.Ioo 0 T, ∃ c : ι → L, Fades l (f.gt s) c ∧
      ∀ᶠ i in l, P.strip 0 s (c i) ≤ y i) :
    Fades l (P.send f) y := by
  have hs := P.sends_bounded ⟨_,_,hf⟩
  refine Fades.mono (Fades.of_lub (hs 0) ?_) le_sup_left
  rintro _ ⟨t,rfl⟩
  dsimp only
  rcases le_or_gt t 0 with ht|ht
  · rw [P.strip_le_case ht, shift_zero]
    exact Fades.of_eventually ho
  rcases lt_or_ge T t with hm|hm
  · have he : f.ge t = ⊥ := le_bot_iff.mp (by simpa [Score.ge_constant, hm.not_ge] using hf.2 t)
    rw [he, P.strip_bot, shift_zero]
    exact Fades.of_eventually ho
  refine Fades.of_approx fun ε hε => ?_
  obtain ⟨s,hs,hs',he⟩ : ∃ s, 0 < s ∧ s < t ∧ (t-s)*rk (f.ge t) < ε := by
    have : ∀ᶠ s in 𝓝[<] t, (t-s)*rk (f.ge t) < ε :=
      Tendsto.eventually (show ContinuousWithinAt (fun s => (t-s)*rk (f.ge t)) _ _ from
        by fun_prop) (eventually_lt_nhds (by simpa))
    exact ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht)).and
      ((eventually_mem_nhdsWithin).and this)).exists
  refine ⟨P.strip 0 s (f.ge t), ?_, ?_⟩
  · obtain ⟨c,hc,hc'⟩ := h s ⟨hs,hs'.trans_le hm⟩
    have hlim := Tendsto.const_mul (s-0) (hc.mono (f.ge_le_gt hs'))
    rw [mul_zero] at hlim
    exact squeeze_zero' (Eventually.of_forall fun _ => gap_nonneg ..)
      (hc'.mono fun i hi => (gap_anti_right hi _).trans (P.gap_strips hs.le _ _)) hlim
  · rw [gap, inf_eq_right.mpr (P.strip_mono_right 0 hs'.le _),
      P.rk_strip ht.le, P.rk_strip hs.le]
    linarith

end Prism
end OAI.NumberTheory.Langlands
