module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Fence
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Print

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

open Auto GL2 MeasureTheory
open scoped ComplexOrder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compact support at finite places, rapid decay at infinity, uniformly on compacta. -/
structure Feather (f : X → Ade L → ℂ) : Prop where
  cont : Continuous (Function.uncurry f)
  fin (s : Set X) (ks : IsCompact s) :
    ∃ b : Fence, ∀ t ∈ s, ∀ x, f t x ≠ 0 → b.pen x
  decay (s : Set X) (ks : IsCompact s) (n : ℕ) :
    ∃ C : ℝ, ∀ t ∈ s, ∀ x : Ade L, ‖x none‖ ^ n * ‖f t x‖ ≤ C

namespace Feather

variable {f : X → Ade L → ℂ} (h : Feather f)
include h

lemma comp {u : Y → X} (c : Continuous u) : Feather (fun t => f (u t)) where
  cont := h.cont.comp ((c.comp continuous_fst).prodMk continuous_snd)
  fin _ k := (h.fin _ (k.image c)).imp fun _ e t ht => e _ ⟨t,ht,rfl⟩
  decay _ k n := (h.decay _ (k.image c) n).imp fun _ e t ht => e _ ⟨t,ht,rfl⟩

lemma bounded (s : Set X) (k : IsCompact s) :
    ∃ C, ∀ t ∈ s, ∀ x, ‖f t x‖ ≤ C := by
  simpa using h.decay _ k 0

lemma scale {u : X → (Ade L)ˣ} (c : Continuous u) :
    Feather (fun t x => f t ((u t).val * x)) where
  cont := h.cont.comp (continuous_fst.prodMk
    ((Units.continuous_val.comp (c.comp continuous_fst)).mul continuous_snd))
  fin s k := by
    obtain ⟨b,e⟩ := h.fin s k
    obtain ⟨a,d⟩ := Fence.of_compact (k.image (f:=fun t => (u t)⁻¹.val) (by fun_prop))
    refine ⟨a.prod b, fun t ht x hx => ?_⟩
    simpa using a.pen_mul b (d _ ⟨t,ht,rfl⟩) (e t ht _ hx)
  decay s k n := by
    obtain ⟨C,e⟩ := h.decay s k n
    obtain ⟨D,d⟩ := k.exists_bound_of_continuousOn
      ((Ade.continuous_ap none).comp (Units.continuous_val.comp c.inv)).continuousOn
    refine ⟨D^n * C, fun t ht x => ?_⟩
    have l : ‖(u t)⁻¹.val none‖ ≤ D := d _ ht
    have pos := (norm_nonneg _).trans l
    have z : ‖x none‖ ≤ D * ‖((u t).val * x) none‖ := by
      conv_lhs => rw [show x = (u t)⁻¹.val * ((u t).val * x) by simp,Ade.mul_apply]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
    grw [z]
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (e t ht _) (pow_nonneg pos _)

lemma slide {u : X → Ade L} (c : Continuous u) :
    Feather (fun t x => f t (u t + x)) where
  cont := h.cont.comp (continuous_fst.prodMk ((c.comp continuous_fst).add continuous_snd))
  fin s k := by
    obtain ⟨b,e⟩ := h.fin s k
    obtain ⟨a,d⟩ := Fence.of_compact (k.image c)
    refine ⟨b.join a, fun t ht x hx => ?_⟩
    simpa using b.pen_sub a (e t ht _ hx) (d _ ⟨t,ht,rfl⟩)
  decay s k n := by
    obtain ⟨B,b⟩ := h.bounded s k
    obtain ⟨C,e⟩ := h.decay s k n
    obtain ⟨D,d⟩ := k.exists_bound_of_continuousOn ((Ade.continuous_ap none).comp c).continuousOn
    refine ⟨max ((2*D)^n * B) (2^n*C),fun t ht x => ?_⟩
    by_cases hx : ‖x none‖ ≤ 2*D
    · apply le_max_of_le_left
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (b t ht _)
        (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hx) _)
    apply le_max_of_le_right
    have z : ‖x none‖ ≤ 2 * ‖(u t + x) none‖ := by
      have : ‖u t none‖ ≤ D := d t ht
      have m := norm_sub_le ((u t + x) none) (u t none)
      rw [← Ade.sub_apply,add_sub_cancel_left] at m
      linarith
    grw [z]
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (e t ht _) (by positivity)


/-- Summable bound allowing dilation in archimedean coordinate. -/
lemma scaled (s : Set X) (k : IsCompact s) (n : ℕ) :
    ∃ b : L → ℝ, Summable b ∧ ∀ t ∈ s, ∀ a : L, a ≠ 0 →
      ∀ x : Ade L, ∀ r : ℝ, 1 ≤ r →
        (∀ p, x (some p) = (Ade.diag a) (some p)) →
        ‖x none‖ = r * ‖B.diag none a‖ →
        r^n * ‖f t x‖ ≤ b a := by
  obtain ⟨w,hw⟩ := h.fin s k
  obtain ⟨N,hN,d⟩ := w.weight (L:=L) n
  obtain ⟨C,e⟩ := h.decay s k N
  refine ⟨_,d.mul_right C, fun t ht a ha x r hr hf hx => ?_⟩
  by_cases p : w.pen (Ade.diag a)
  · rw [Set.indicator_of_mem (show a ∈ _ from p), inv_pow,le_inv_mul_iff₀]
    · grw [pow_le_pow_right₀ hr hN]
      rw [← mul_assoc, mul_comm _ (r ^ N), ← mul_pow, ← hx]
      exact e t ht x
    exact pow_pos (norm_pos_iff.mpr ((map_ne_zero _).mpr ha)) _
  have : f t x = 0 := by
    by_contra ne
    exact p fun u => by rw [← hf]; exact hw t ht x ne u
  rw [Set.indicator_of_notMem (show a ∉ _ from p),this,norm_zero,mul_zero,zero_mul]

lemma score : Score (fun a t => f t (Ade.diag a)) where
  cont _ := h.cont.comp (continuous_id'.prodMk continuous_const)
  dom s k := by
    obtain ⟨b,d,e⟩ := h.scaled s k 0
    obtain ⟨C,c⟩ := h.bounded s k
    refine ⟨Function.update b 0 C, ?_, fun a t ht => ?_⟩
    · apply d.congr_cofinite
      filter_upwards [eventually_cofinite_ne 0] with a ha
      rw [Function.update_of_ne ha]
    · by_cases ha : a = 0
      · rw [ha,Function.update_self]; exact c t ht _
      rw [Function.update_of_ne ha]
      simpa using e t ht a ha (Ade.diag a) 1 le_rfl (fun _ => rfl) (by simp)

lemma print (t : X) : Print (f t) :=
  ((h.comp (continuous_const (y:=t))).slide continuous_id').score

lemma scaled_sum (s : Set X) (k : IsCompact s) (n : ℕ) :
    ∃ C, ∀ t ∈ s, ∀ r : ℝ, 0 ≤ r →
      Real.exp r ^ n *
        ‖(∑' a, f t ((Ade.dial L r).val * Ade.diag a)) - f t 0‖ ≤ C := by
  obtain ⟨b,d,e⟩ := h.scaled s k n
  refine ⟨∑' a, ‖b a‖, fun t ht r hr => ?_⟩
  have summ : Summable (fun a => f t ((Ade.dial L r).val * Ade.diag a)) :=
    (h.scale (continuous_const (y:=Ade.dial L r))).score.summable t
  rw [summ.tsum_eq_add_tsum_ite 0,map_zero,mul_zero,add_sub_cancel_left]

  have z : Summable (fun a => if a = 0 then 0 else f t ((Ade.dial L r).val * Ade.diag a)) := by
    apply summ.congr_cofinite
    filter_upwards [eventually_cofinite_ne 0] with a ha
    exact (ite_eq_right ha).symm
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm z.norm) (by positivity)).trans ?_
  rw [← tsum_mul_left]
  refine (z.norm.mul_left _).tsum_le_tsum (fun a => ?_) d.norm
  split
  · simp
  next ne =>
    refine (e t ht a ne _ _ (Real.one_le_exp_iff.mpr hr) ?_ ?_).trans (le_abs_self _)
    · intro p
      rw [Ade.mul_apply]
      change Ade.post none _ (some p) * _ = _
      rw [Ade.post_apply_of_ne (by simp),one_mul]
    · rw [Ade.mul_apply,Ade.diag_apply]
      change ‖Ade.post none (algebraMap _ _ (Real.exp r)) none * _‖ = _
      rw [Ade.post_apply, ← Algebra.smul_def, norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]

end Feather
end Theta
end OAI.NumberTheory.RankCircuits.LT
