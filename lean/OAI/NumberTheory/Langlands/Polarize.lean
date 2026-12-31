module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.Polarize.Threshold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Turning a rank response into a binary response

For families of cuts indexed by an auxiliary label space, closed under
two-copy lattice updates, polarize to approximate the binary answer to
"does the rank of the cut exceed a given threshold?" by a new family member.
Approximation is measured in expected rank distance. Used to infer
readability of upper level sets.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Set Topology MeasureTheory

namespace Polarize

local notation "I" => Icc (0 : ℝ) 1

/-- A sequence of update words tending to 1 above t and to 0 at/below t. -/
theorem threshold_any {t : ℝ} (ht : t ∈ Ico 0 1) :
    ∃ s : ℕ → List Bool,
      (∀ x ∈ I, x ≤ t → Tendsto (fun n ↦ updates (s n) x) atTop (𝓝 0)) ∧
      (∀ x ∈ I, t < x → Tendsto (fun n ↦ updates (s n) x) atTop (𝓝 1)) := by
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictAnti_tendsto' ht.2
  choose s hl hr using fun n ↦ separate ht.1 (hu n).1 (hu n).2.le
    (sub_pos.mpr (hu n).1)
  have h0 : Tendsto (fun n ↦ u n - t) atTop (𝓝 0) := by simpa using hu'.sub_const t
  refine ⟨s, ?_, ?_⟩

  · intro x hx hx'
    exact squeeze_zero (fun _ ↦ (updates_mem _ hx).1)
      (fun n ↦ (updates_mono _ hx ⟨ht.1,ht.2.le⟩ hx').trans (hl n).le) h0
  · intro x hx hx'
    have h1 : Tendsto (fun n ↦ 1 - (u n - t)) atTop (𝓝 1) := by simpa using h0.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ (updates_mem _ hx).2)
    filter_upwards [hu'.eventually (gt_mem_nhds hx')] with n (hn : u n < x)
    exact (hr n).le.trans
      (updates_mono _ ⟨ht.1.trans (hu n).1.le,(hu n).2.le⟩ hx hn.le)

theorem integral_error_lt {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {c : G → ℝ} (hc : Measurable c) (hb : ∀ g, c g ∈ I)
    {t ε : ℝ} (ht : t ∈ Ico 0 1) (hε : 0 < ε) :
    ∃ s, (∫ g, if t < c g then 1 - updates s (c g) else updates s (c g) ∂μ) < ε := by
  obtain ⟨s, hl, hr⟩ := threshold_any ht
  let f (n : ℕ) (g : G) := updates (s n) (c g)
  let e (n : ℕ) (g : G) := if t < c g then 1 - f n g else f n g

  have h : Tendsto (fun n ↦ ∫ g, e n g ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1) _ (integrable_const _)
    · intro n
      refine Eventually.of_forall fun g ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      have : 0 ≤ f n g ∧ f n g ≤ 1 := updates_mem _ (hb g)
      unfold e
      split <;> constructor <;> linarith
    · refine Eventually.of_forall fun g ↦ ?_
      by_cases hg : t < c g
      · simpa only [e, ite_eq_left hg, sub_self] using (hr _ (hb g) hg).const_sub 1
      · simpa only [e, ite_eq_right hg] using hl _ (hb g) (not_lt.mp hg)
    · intro n
      have hf : Measurable (f n) := (updates_continuous _).measurable.comp hc
      exact (Measurable.ite (measurableSet_lt measurable_const hc)
        (measurable_const.sub hf) hf).aestronglyMeasurable
  rw [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, hn⟩

end Polarize

namespace WireSys
open scoped Ac
open Polarize

variable {C : Ac} [Tensor C] (S : WireSys C) [S.Independent] {G : Type*}

variable (P : ∀ {X}, (G → S.pred X) → Prop)
  (h_and : ∀ {X} {x : G → S.pred X}, P x →
    P (fun g ↦ S.ten.cyl X (x g) ⊓ S.ten.lcyl X (x g)))
  (h_or : ∀ {X} {x : G → S.pred X}, P x →
    P (fun g ↦ S.ten.cyl X (x g) ⊔ S.ten.lcyl X (x g)))

include h_and h_or

theorem family_updates {X} (hX : 0 < S.mass X) {x : G → S.pred X} (hx : P x)
    (s : List Bool) :
    ∃ (Y : C) (y : G → S.pred Y), 0 < S.mass Y ∧ P y ∧
      ∀ g, rk (y g) / S.mass Y = updates s (rk (x g) / S.mass X) := by
  induction s with
  | nil => exact ⟨_, x, hX, hx, fun _ ↦ by rw [updates]⟩
  | cons b s ih =>
    obtain ⟨Y, y, hY, hy, hr⟩ := ih
    have hr' g : rk (S.ten.cyl Y (y g) ⊓ S.ten.lcyl Y (y g)) = rk (y g) * rk (y g) :=
      S.rk_rect _ _
    have h : 0 < S.mass (Y ⊗ₒ Y) := by rw [mass_tensor]; positivity
    cases b
    · refine ⟨_, _, h, h_or hy, fun g ↦ ?_⟩
      rw [updates, ← hr, mass_tensor,
        eq_sub_of_add_eq (rk_sup_add_rk_inf _ _), hr', rk_cyl, rk_lcyl]
      field_simp
      ring
    · refine ⟨_, _, h, h_and hy, fun g ↦ ?_⟩
      rw [updates, ← hr, mass_tensor, hr', div_pow, sq, sq]


public theorem family_polarize [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {X} (hX : 0 < S.mass X) {x : G → S.pred X} (hx : P x)
    (hm : Measurable fun g ↦ rk (x g))
    {t ε : ℝ} (ht : t ∈ Ico 0 1) (hε : 0 < ε) :
    ∃ (Y : C) (y : G → S.pred Y), 0 < S.mass Y ∧ P y ∧
      (∫ g, dist (if t < rk (x g) / S.mass X then ⊤ else ⊥) (y g) ∂μ)
        < ε * S.mass Y := by
  have h0 {Z} : rk (⊥ : S.pred Z) = 0 := S.len.bot
  let c g := rk (x g) / S.mass X
  have hb g : c g ∈ Icc 0 1 :=
    ⟨div_nonneg (h0 ▸ rk_mono bot_le) hX.le, (div_le_one hX).mpr (S.rk_le_mass _)⟩
  obtain ⟨s, hs⟩ := integral_error_lt μ (hm.div_const _) hb ht hε
  obtain ⟨Y, y, hY, hy, hr⟩ := family_updates S P h_and h_or hX hx s
  have hd g :
      dist (if t < c g then ⊤ else ⊥) (y g) / S.mass Y =
      if t < c g then 1 - updates s (c g) else updates s (c g) := by
    dsimp only [c]
    rw [← hr, dist_eq_rdist]
    split <;> simp [rdist, gap, h0, sub_div, hY.ne']
  refine ⟨_, _, hY, hy, (div_lt_iff₀ hY).mp ?_⟩
  dsimp only [c] at hd
  simpa only [← hd, integral_div] using hs

end WireSys
end OAI.NumberTheory.Langlands
