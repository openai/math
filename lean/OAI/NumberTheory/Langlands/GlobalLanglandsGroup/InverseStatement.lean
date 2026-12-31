module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pole
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Unpacked formulation of `inv:pole`

The conclusion in contradiction form: there is a test for which one cannot
have an entire modified completion with the required properties. Thus, for
any admissible family of meromorphic continuations, at least one has a pole.

Writing each polynomial by its (reciprocal) roots as in `inv:modified`. We
include archimedean places via the multiset of Gamma-real shifts. This is a
consequence of `PoleCriterion`; note we needn't assume growth of unmodified
local roots or nonvanishing or convergence separately.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Set Filter
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F]

namespace Inverse

/-- Conductor times archimedean factors. As usual, off the poles; at a
pole the convention here yields zero. -/
noncomputable def infiniteFactor (E : EulerData F) (s : ℂ) : ℂ :=
  (E.conductor : ℂ) ^ ((s - 1/2) / 2) *
    (E.shifts.map (fun μ ↦ Complex.Gammaℝ (s + μ))).prod

structure EntireModification (S : Finset (FinPlace F)) (B : ℕ) (D E : EulerData F)
    (M : ℂ → ℂ) : Prop where
  arch : E.arch = D.arch
  outside (v) (hv : v ∉ S) : E.roots v = D.roots v
  degree (v) (hv : v ∈ S) : (E.roots v).card ≤ B
  bound (v) (hv : v ∈ S) (α : ℂ) (ha : α ∈ E.roots v) : ‖α‖ ≤ B
  ratio : E.conductor / D.conductor ≤ B
  entire : Differentiable ℂ M
  right : ∀ᶠ s : ℂ in comap Complex.re atTop,
    M s = infiniteFactor E s *
      ∏' v, ((E.roots v).map fun a ↦ 1 - a * (v.q : ℂ) ^ (-s)).prod⁻¹
  reflect (s : ℂ) : ‖M s‖ = ‖M (1 - conj s)‖
  poly (a b : ℝ) : ∃ (k : ℕ) (T : ℝ), ∀ s : ℂ, s.re ∈ Icc a b → T ≤ |s.im| →
    ‖M s / infiniteFactor E s‖ ≤ |s.im| ^ k

variable {S : Finset (FinPlace F)} {B : ℕ} {D E : EulerData F} {M : ℂ → ℂ}

theorem EntireModification.semantic (h : EntireModification S B D E M)
    (hgr : ∃ σ, E.HasGrowth σ) :
    IsModification S B D E ∧ ¬ HasPole E := by
  let A := E.conductorFactor.translate (-(1/2)) * E.archFactor
  have an (s : ℂ) : E.conductorFactor.translate (-(1/2)) s ≠ 0 := by
    rw [MerUnits.translate_apply]
    exact E.conductorFactor_ne_zero _
  have a (s) : infiniteFactor E s = A s := by
    rw [infiniteFactor, MerUnits.mul_apply_left (an s), MerUnits.translate_apply,
      E.archFactor_apply, E.conductorFactor_apply, sub_eq_add_neg]
  have am (s) : 0 ≤ A⁻¹.ord s := by
    rw [MerUnits.ord_inv, MerUnits.ord_mul, MerUnits.ord_translate, E.ord_conductorFactor,
      zero_add, neg_nonneg]
    exact E.ord_archFactor_nonpos _
  have eh : ∀ᶠ s : ℂ in comap Complex.re atTop,
      M s = A s * E.eulerProduct s ∧ A s ≠ 0 := by
    filter_upwards [h.right, E.eventually_archFactor_ne_zero] with s es ea
    refine ⟨?_, (MerUnits.mul_apply_left (an s) _).symm ▸ mul_ne_zero (an s) ea⟩
    simpa only [a, EulerData.eulerProduct, E.localFinite_apply] using es
  have mn : ∃ s, M s ≠ 0 := by
    obtain ⟨σ, hs⟩ := hgr
    have : (comap Complex.re atTop).NeBot :=
      NeBot.comap_of_surj inferInstance (fun y ↦ ⟨y, rfl⟩)
    obtain ⟨s, ⟨e, ne⟩, re⟩ := (eh.and (tendsto_comap.eventually
      (eventually_gt_atTop (σ + 1)))).exists
    exact ⟨s, e.symm ▸ mul_ne_zero ne (hs.eulerProduct_ne_zero re)⟩
  let m := MerUnits.ofEntire M h.entire.analyticAt mn
  have mo (s) : 0 ≤ m.ord s := (m.ord_nonneg_iff s).mpr (h.entire.analyticAt _)
  have ec : E.Continues (A⁻¹ * m) := by
    refine ⟨hgr, ?_⟩
    filter_upwards [eh] with s hs
    rw [MerUnits.mul_apply (am s) (mo s), MerUnits.inv_apply, MerUnits.ofEntire_apply, hs.1,
      inv_mul_cancel_left₀ hs.2]
  have cm : E.completedCentered = m := by
    change A * E.L = _
    rw [ec.L_eq, mul_inv_cancel_left]
  refine ⟨⟨h.arch, h.outside, h.degree, h.bound, h.ratio, ec.hasContinuation, ?_, ?_⟩, ?_⟩
  · intro _ s
    have e : ‖m s‖ = ‖m (1 - conj s)‖ := h.reflect s
    rw [← cm, E.completedCentered_apply, E.completedCentered_apply, norm_mul, norm_mul] at e
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (E.conductorFactor_ne_zero _)) e
  · intro _ l r
    obtain ⟨k, T, hT⟩ := h.poly l r
    refine ⟨k, ?_⟩
    apply mem_inf_iff_superset.mpr
    refine ⟨_, mem_principal_self _, _, tendsto_comap.eventually (eventually_ge_atTop T), ?_⟩
    rintro s ⟨hs, hs'⟩
    change E.L.val ∈ Mer.Reg s ∧ ‖E.L s‖ ≤ _
    rw [ec.L_eq, MerUnits.val_mem_Reg, MerUnits.ord_mul, zpow_natCast]
    refine ⟨add_nonneg (am s) (mo s), ?_⟩
    rw [MerUnits.mul_apply (am s) (mo s), MerUnits.inv_apply, ← a, mul_comm, ← div_eq_mul_inv]
    exact hT _ hs hs'
  · rintro ⟨s, hs⟩
    rw [← E.ord_completedCentered, cm] at hs
    exact hs.not_ge (mo s)

end Inverse

open Inverse

theorem PoleCriterion.direct {n : ℕ} [NeZero n] (hp : PoleCriterion F n)
    {S} {π : AutoFamily F n} (h : Test S π) (B : ℕ) :
    ∃ m ≤ n, ∃ (_ : NeZero m) (τ : UCusp F m), ∀ E M,
      ¬ EntireModification S B (π.pair τ.loc) E M := by
  obtain ⟨m, hm, hm', τ, hτ⟩ := (hp S π h).detects B
  refine ⟨m, hm, hm', τ, fun E _ e ↦ ?_⟩
  obtain ⟨he, hn⟩ := e.semantic ((hp S π h).growth m hm τ E e.outside)
  exact hn (hτ E he)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
