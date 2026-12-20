module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.AtTopBotIxx

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Filter Topology Set OAI.NumberTheory.HeckeWeil.AR

/-- The cut-level optimization problem. -/
structure Delay (L : Type*) [RankLat L] where
  Small : L → Prop
  deg : L → ℝ
  /-- Desired optimum values. -/
  value : ℝ → ℝ

namespace Delay

variable {L : Type*} [RankLat L]

/-- A maximizing cut at delay `s`. -/
def Opt (D : Delay L) (s : ℝ) (X : L) : Prop :=
  D.Small X ∧ D.deg X + s * len X = D.value s

def leader (D : Delay L) (s : ℝ) : L :=
  sSup {X | D.Opt s X}

/-- Assumptions for optimizer calculus. -/
structure Good (D : Delay L) : Prop where
  sup {X Y} : D.Small X → D.Small Y → D.Small (X ⊔ Y)
  inf {X Y} : D.Small X → D.Small Y → D.Small (X ⊓ Y)
  super {X Y} : D.Small X → D.Small Y →
    D.deg X + D.deg Y ≤ D.deg (X ⊓ Y) + D.deg (X ⊔ Y)
  closed : IsClosed {z : L × ℝ | D.Small z.1 ∧ z.2 ≤ D.deg z.1}
  bound {X} : D.Small X → ∀ s, D.deg X + s * len X ≤ D.value s
  attain (s) : ∃ X, D.Opt s X

namespace Good

variable {D : Delay L} (h : D.Good) {X Y : L} {s t : ℝ}

/-- Containment in the candidate for greatest optimizer. -/
theorem le_leader (hX : D.Opt s X) : X ≤ D.leader s :=
  le_sSup (s := {Z | D.Opt s Z}) hX

include h

theorem gap_le (hX : D.Small X) (hY : D.Small Y) (s t : ℝ) :
    (t - s) * gap X Y ≤
      D.value s - (D.deg X + s * len X) + (D.value t - (D.deg Y + t * len Y)) := by
  rw [gap]
  linear_combination h.super hX hY + h.bound (h.inf hX hY) s + h.bound (h.sup hX hY) t
    - t * len_val X Y

theorem opt_mono (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y := by
  have q := h.gap_le hX.1 hY.1 s t
  rw [hX.2,hY.2,sub_self,sub_self,add_zero] at q
  exact le_of_gap (nonpos_of_mul_nonpos_right q (sub_pos.mpr hlt))

/-- As the threshold tends strictly from the right, any selector of optimizers tends to the
leader. This directly gives right continuity and also propagates any closed property we can
arrange for a selector. -/
theorem right_limit {f : ℝ → L} (hf : ∀ t, s < t → D.Opt t (f t)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s)) := by
  let X := ⨅ t : Ioi s, f t
  have hm : Monotone fun t : Ioi s => f t := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hl
    · exact le_refl _
    exact h.opt_mono (hf a a.property) (hf b b.property) hl
  have hlim : Tendsto f (𝓝[>] s) (𝓝 X) := by
    rw [← map_coe_Ioi_atBot, tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  have hX : D.Opt s X := by
    obtain ⟨Y, hY⟩ := h.attain s
    have hr : Tendsto (fun t => t) (𝓝[>] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hbound := h.closed.mem_of_tendsto
      (hlim.prodMk_nhds
        (((tendsto_const_nhds (x := D.deg Y)).add (hr.mul_const (len Y))).sub
          (hr.mul hlim.len))) (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact ⟨(hf _ ht).1,
              sub_le_iff_le_add.mpr ((h.bound hY.1 t).trans_eq (hf _ ht).2.symm)⟩)
    exact ⟨hbound.1, le_antisymm (h.bound hbound.1 s)
      (hY.2 ▸ sub_le_iff_le_add.mp hbound.2)⟩
  have he : D.leader s = X :=
    le_antisymm
      (sSup_le fun _ hY => le_iInf fun t => h.opt_mono hY (hf _ t.property) t.property)
      (le_leader hX)
  rw [he]
  exact ⟨hX, hlim⟩

theorem opt_leader (s : ℝ) : D.Opt s (D.leader s) := by
  choose f hf using h.attain
  exact (h.right_limit (s := s) fun t _ => hf t).1

theorem mono : Monotone D.leader := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hl
  · exact le_refl _
  exact h.opt_mono (h.opt_leader _) (h.opt_leader _) hl

theorem right (s : ℝ) : Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (h.right_limit fun t _ => h.opt_leader t).2

/-- Regularity except countably many thresholds. -/
theorem countable : Set.Countable {s | ¬ ContinuousAt D.leader s} := by
  have h' : Monotone (len ∘ D.leader) := len_mono.comp h.mono
  refine h'.countable_not_continuousAt.mono fun s hs => ?_
  intro hcont
  apply hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp hcont.tendsto).congr'
    (.of_forall fun t => ?_)
  change dist _ _ = dist _ _
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h' hst)), dist_comm,
      dist_rank_of_le (h.mono hst)]
    rfl
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h' hts)),
      dist_rank_of_le (h.mono hts)]
    rfl

theorem eq_of_continuousAt (hs : ContinuousAt D.leader s) (hX : D.Opt s X) :
    X = D.leader s := by
  refine le_antisymm (le_leader hX) ?_
  apply le_of_tendsto (hs.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.opt_mono (h.opt_leader _) hX ht

/-- Stability estimate at a regular threshold. -/
theorem stable (hs : ContinuousAt D.leader s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X, D.Small X → D.value s - (D.deg X + s * len X) < δ →
      dist X (D.leader s) < ε := by
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨a, ha, ha'⟩ : ∃ a < s, dist (D.leader a) (D.leader s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Iio s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  obtain ⟨b, hb, hb'⟩ : ∃ b > s, dist (D.leader b) (D.leader s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Ioi s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  refine ⟨min ((s-a) * (ε / 4)) ((b-s) * (ε / 4)), lt_min
    (mul_pos (sub_pos.mpr ha) hε') (mul_pos (sub_pos.mpr hb) hε'), ?_⟩
  intro X hX hdef
  have hl := h.gap_le (h.opt_leader a).1 hX a s
  have hr := h.gap_le hX (h.opt_leader b).1 s b
  rw [(h.opt_leader a).2, sub_self, zero_add] at hl
  rw [(h.opt_leader b).2, sub_self, add_zero] at hr
  have hl' := (mul_lt_mul_iff_right₀ (sub_pos.mpr ha)).mp (hl.trans_lt (lt_min_iff.mp hdef).1)
  have hr' := (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp (hr.trans_lt (lt_min_iff.mp hdef).2)
  rw [dist_comm, dist_eq_d1] at ha'
  rw [dist_eq_d1] at hb'
  rw [dist_eq_d1, d1]
  linear_combination gap_triangle X (D.leader b) (D.leader s) +
    gap_triangle (D.leader s) (D.leader a) X + hl' + hr' +
    ((gap_le_d1 ..).trans_lt ha') + ((gap_le_d1 ..).trans_lt hb')

end Good
end Delay
end OAI.NumberTheory.ShaFiniteness
