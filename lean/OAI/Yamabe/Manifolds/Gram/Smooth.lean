module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.IsGram.Isometry
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace OAI

/-! Pointwise smoothness of Gram operations. -/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open Filter Topology
open scoped ContDiff Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open ContinuousLinearMap
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {g : Gram E} {h : Gram F}
variable {n : WithTop ℕ∞}

lemma Gram.self_le (g : Gram E) (x : E) : g x x ≤ ‖g‖ * ‖x‖ ^ 2 :=
  (le_abs_self _).trans ((g.le_opNorm₂ x x).trans (by rw [mul_assoc, sq]))

section
variable [FiniteDimensional ℝ E]

lemma IsGram.norm_sq_le (hg : IsGram g) (x : E) : ‖x‖ ^ 2 ≤ ‖g.inverse‖ * g x x := by
  obtain ⟨l, hl, hx⟩ := exists_dual_vector'' ℝ x
  change l x = ‖x‖ at hx
  have hi := hg.sq_le (g.inverse l) x
  rw [hg.apply_inverse, hx] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (hg.nonneg x))
  calc
    _ ≤ ‖l‖ * ‖g.inverse l‖ := (le_abs_self _).trans (l.le_opNorm _)
    _ ≤ 1 * (‖g.inverse‖ * 1) :=
      mul_le_mul hl ((g.inverse.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hl (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = _ := by simp

lemma IsGram.near_pos (hg : IsGram g) :
    ∀ᶠ k : Gram E in 𝓝 g, ∀ x, x ≠ 0 → 0 < k x x := by
  have hc : ContinuousAt (fun k ↦ ‖g - k‖ * ‖g.inverse‖) g :=
    by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (a := (1 : ℝ)) (by simp))] with k hk x hx
  have hi : (g - k) x x < g x x :=
    calc
      _ ≤ ‖g - k‖ * ‖x‖ ^ 2 := Gram.self_le _ _
      _ ≤ ‖g - k‖ * (‖g.inverse‖ * g x x) :=
        mul_le_mul_of_nonneg_left (hg.norm_sq_le x) (norm_nonneg _)
      _ < _ := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left (hg.pos hx) hk
  rw [sub_apply, sub_apply, sub_lt_self_iff] at hi
  exact hi

lemma IsGram.contDiffAt_inverse (hg : IsGram g) :
    ContDiffAt ℝ n inverse g := hg.isInvertible.contDiffAt_map_inverse

end

private lemma smooth_flip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E →L[ℝ] F →L[ℝ] H} {x : X} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y ↦ (f y).flip) x :=
  (flipₗᵢ ℝ E F H).contDiff.contDiffAt.comp x hf

lemma Gram.contDiff_pull :
    ContDiff ℝ n (fun p : (E →L[ℝ] F) × Gram F ↦ p.2.pull p.1) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  unfold pull bilinearComp
  exact smooth_flip ((smooth_flip (contDiffAt_snd.clm_comp contDiffAt_fst)).clm_comp contDiffAt_fst)

variable [FiniteDimensional ℝ E]

lemma IsGram.contDiffAt_adj (hg : IsGram g) (h : Gram F) :
    ContDiffAt ℝ n (fun p ↦ Gram.adj p.1 p.2) (g, h) := by
  unfold Gram.adj precompR
  refine ContDiffAt.clm_comp ?_ (smooth_flip (contDiffAt_const.clm_comp contDiffAt_snd))
  exact contDiffAt_const.clm_apply (hg.contDiffAt_inverse.comp (g, h) contDiffAt_fst)

lemma IsGram.contDiffAt_trace (hg : IsGram g) :
    ContDiffAt ℝ n (Gram.trace (F := F)) g := by
  unfold Gram.trace
  simp only [dite_eq_left (inferInstance : FiniteDimensional ℝ E)]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.clm_comp ?_ contDiffAt_const
  exact contDiffAt_const.clm_apply (hg.contDiffAt_inverse.clm_apply contDiffAt_const)

lemma IsGram.contDiffAt_hom (hg : IsGram g) (h : Gram F) :
    ContDiffAt ℝ n (fun p ↦ Gram.hom p.1 p.2) (g, h) := by
  unfold Gram.hom precompL precompR
  refine ContDiffAt.clm_comp ?_ ?_
  · exact contDiffAt_const.clm_apply (hg.contDiffAt_trace.comp _ contDiffAt_fst)
  · exact smooth_flip (contDiffAt_const.clm_comp
      (smooth_flip (contDiffAt_const.clm_comp contDiffAt_snd)))

private lemma smooth_inverse {x : E} {f : E → E} {f' : E →L[ℝ] E}
    (hf : ContDiffAt ℝ ω f x) (hd : HasFDerivAt f f' x)
    (hi : ∀ a, f' a = 0 → a = 0) :
    ∃ r, ContDiffAt ℝ ω r (f x) ∧ r (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (r y) = y := by
  obtain ⟨e, rfl⟩ := Gram.isInvertible_of_injective rfl ((injective_iff_map_eq_zero f').mpr hi)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨_, hf.to_localInverse hd hn, hf.localInverse_apply_image hd hn,
    (hf.hasStrictFDerivAt' hd hn).eventually_right_inverse⟩

private lemma smooth_root (hg : IsGram g) {A : E →L[ℝ] E} (ha : IsGram (g ∘L A)) :
    ∃ r, ContDiffAt ℝ ω r (A ∘L A) ∧ r (A ∘L A) = A ∧
      ∀ᶠ y in 𝓝 (A ∘L A), r y ∘L r y = y := by
  refine smooth_inverse (x := A) (contDiffAt_id.clm_comp contDiffAt_id)
    ((hasFDerivAt_id _).clm_comp (hasFDerivAt_id _)) ?_
  exact fun _ ↦ hg.sylvester ha (B := A) fun _ ↦ ha.pos

/-- Metric transport admits a local analytic extension. Use this rather than
a mere `ContDiffWithinAt` when composing to prove Manifolds-smoothness. -/
lemma IsGram.smooth_transport (hg : IsGram g) {h : Gram E} (hh : IsGram h) :
    ∃ f, ContDiffAt ℝ ω f (g, h) ∧ ∀ᶠ p in 𝓝 (g, h),
      IsGram p.1 → IsGram p.2 → p.1.transport p.2 = f p := by
  let s : Gram E × Gram E → (E →L[ℝ] E) := fun p ↦ p.2.inverse ∘L p.1
  have hs : ContDiffAt ℝ ω s (g, h) :=
    (hh.contDiffAt_inverse.comp (g, h) contDiffAt_snd).clm_comp contDiffAt_fst
  have sq : g.transport h ∘L g.transport h = s (g, h) := hg.transport_sq hh
  have hroot := smooth_root hh (hg.positive_transport hh)
  rw [sq] at hroot
  obtain ⟨r, hr, he, hre⟩ := hroot
  let f := r ∘ s
  have hf : ContDiffAt ℝ ω f (g, h) := hr.comp _ hs
  change f (g, h) = _ at he
  have hc : ContinuousAt (fun p ↦ p.2 ∘L f p) (g, h) :=
    (contDiffAt_snd.clm_comp hf).continuousAt
  have hp : IsGram (h ∘L f (g, h)) := he.symm ▸ hg.positive_transport hh
  refine ⟨f, hf, ?_⟩
  filter_upwards [hc.eventually hp.near_pos, hs.continuousAt.eventually hre] with p hpos hsq hg hh
  exact hg.transport_eq_of_sq hh hpos hsq

end Yamabe.Manifolds

end

end

end OAI
