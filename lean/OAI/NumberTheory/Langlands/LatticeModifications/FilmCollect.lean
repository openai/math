module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.Existence
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyTower
import OAI.NumberTheory.Langlands.LatticeModifications.Sieve
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Ray

/-! # Collecting the film -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open BL
open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B D E : FB C}

namespace Film
open Pane
variable [Measured C] [LengthComplete C]
variable {A : Type*} (p : Film A B)
variable {j w : ℝ}

open Filter Topology

namespace View

open CategoryTheory.Langlands

variable [GeneralizedBooleanAlgebra A] {p} {μ : A → ℝ} {b : Law} (h : p.View μ b)
include h

theorem maskBound (hj : b.ok j) (w : ℝ) :
    MaskBound (p.cut j w) (fun a => max w 0 * (μ a * b.B j)) where
  anti := p.cut_anti h.toLens hj.1 w
  mass := ⟨by rw [h.mass.bot,zero_mul,mul_zero],
    fun _ _ d => by rw [h.mass.add d,add_mul,mul_add]⟩
  bound a := by
    rw [← colength, p.gap_cut (h.reach _) hj.1]
    exact mul_le_mul_of_nonneg_left ((h.fence a).bound hj) (le_max_right ..)

omit [LengthComplete C] in
theorem colength_ray (Ω : A) (hj : b.ok j) (hw : 0 < w)
    {r : ℝ} (hr : r < w * (μ Ω * b.B j)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ j*t ≤ w ∧
      ∀ᶠ q : Finpartition Ω in atBot, ∀ S : A → Sb (win w p.M.model),
        (∀ a ∈ q.parts, (tau (w-j*t) _).pull (S a) ≤ p.shade j t w a) →
          r < ∑ a ∈ q.parts, gap ⊤ (S a) := by
  rw [mul_left_comm] at hr
  obtain ⟨r',hr',hr⟩ := slack hr
  filter_upwards [h.short_ray hj hw hr'] with t ht
  obtain ⟨ht,hw',he⟩ := ht
  refine ⟨ht, hw', ?_⟩
  filter_upwards [(Mask.eventually_bits Ω).mp (Mask.eventually_tiny.mp he Ω)]
    with q hq S hs
  apply hr.trans_le
  rw [← h.mass.sum_parts q, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have h1 := p.shift_lift (h.reach a) hj.1 ht.le hw' (hs a ha)
  have h2 := (Sash.window p.M w).gap_lift ⊤ (S a)
  rw [Sash.lift_top] at h2
  exact (hq a ha _ h1).trans h2.le

theorem captures (Ω : A) (hj : b.ok j) (w : ℝ) :
    Captures Ω (p.cut j w) (fun a => max w 0 * (μ a * b.B j)) where
  toMaskBound := h.maskBound hj w
  rich ε he := by
    rcases le_or_gt w 0 with hw | hw
    · refine ⟨Classical.ofNonempty,fun q hq => ?_⟩
      conv_lhs => rw [max_eq_right hw, zero_mul]
      exact (sub_le_self 0 he.le).trans ((len C).rk_nonneg _)
    obtain ⟨t,ht,hw',hr⟩ := (h.colength_ray Ω hj hw (sub_lt_self _ he)).exists
    obtain ⟨q,hq⟩ := hr.exists
    refine ⟨q,fun q' hle => ?_⟩
    rw [Stage.rk_refine,max_eq_left hw.le]
    simp only [Length.rk_eq_quot_ker, ← colength]
    refine (hq _ ?_).le
    intro a ha
    have H := (p.resolves h.toLens hj.1 ht.le hw').ker_send
      (fun a => p.pull_shade (h.reach a) hj.1 ht.le hw') ((Mask.decides_part ha).mono hle)
    rw [Mor.ker_seq,inf_eq_right.mpr (q.le ha)] at H
    exact H

theorem collects (hc : ∀ w : ℝ, Climb (len C) (fun X => tau w X = 0))
    (Ω : A) (hj : b.ok j) :
    p.Collects Ω j (fun a => μ a * b.B j) := by
  refine collectBundle_spec (bundle_exists
    (fun _ _ he a => p.down_cut (h.reach a) hj.1 he) fun w =>
      (h.captures Ω hj w).exists_assembly (hc w) fun q => ?_)
  refine Stage.ext fun i _ => ?_
  rw [← tau_nat, tau_win, Mor.zero_seq,Mor.seq_zero]

end View
end Film

theorem collectsFilms [Measured C] [LengthComplete C]
    (hc : ∀ w : ℝ, Climb (len C) (fun X => tau w X = 0)) : CollectsFilms C :=
  fun _ _ _ h Ω _ hj => h.collects hc Ω hj

end OAI.NumberTheory.Langlands.LatticeModifications
