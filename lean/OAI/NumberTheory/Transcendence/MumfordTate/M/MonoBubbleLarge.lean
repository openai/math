module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble

/-! We can arrange a second denominator zero in the captured-loop curve. -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open Curves Path.Homotopic.Quotient Polynomial

lemma Captures.compact {S W α : Type*} [TopologicalSpace S] [TopologicalSpace W]
    [Finite α] {x : W} {g : C(S, W)} {γ : α → πpath x x} (h : Captures g γ) :
    ∃ K : Set S, IsCompact K ∧ Captures (g.restrict K) γ := by
  obtain ⟨a, p, hp⟩ := h
  have ex (i) : ∃ q : Path a a, p.trans ((mk q).map g) = (γ i).trans p := by
    obtain ⟨q, h⟩ := hp i
    obtain ⟨q, rfl⟩ := mk_surjective q
    exact ⟨q, h⟩
  choose q hq using ex
  let K := insert a (⋃ i, Set.range (q i))
  let a' : K := ⟨a, Set.mem_insert _ _⟩
  refine ⟨K, (isCompact_iUnion fun i ↦ isCompact_range (q i).continuous).insert _, a',
    p, fun i ↦ ?_⟩
  let q' : Path a' a' :=
    { toFun := fun t ↦ ⟨q i t, Or.inr (Set.mem_iUnion.mpr ⟨i, t, rfl⟩)⟩
      continuous_toFun := (q i).continuous.subtype_mk _
      source' := Subtype.ext (q i).source
      target' := Subtype.ext (q i).target }
  exact ⟨mk q', hq i⟩

lemma BubbleTheorem.large (h : BubbleTheorem)
    {ι : Type} [Finite ι] {W : Set ((ι → ℂ) × ℂ)} (hW : IsOpen W)
    {x : W} {n : ℕ} (γ : Fin n → πpath x x) (u : ι → ℚ) (v : ℚ) :
    ∃ b : Bubble ι, b.Q.eval 0 = 0 ∧ (∀ i, (b.P i).eval 0 = u i) ∧
      b.R.eval 0 = v ∧ (∃ z : ℂ, z ≠ 0 ∧ aeval z b.Q = 0) ∧ Captures (b.map W) γ := by
  obtain ⟨b, hq, hp, hr, hc⟩ := h hW γ u v
  obtain ⟨K, hK, cap⟩ := hc.compact
  obtain ⟨M, bd⟩ := hK.exists_bound_of_continuousOn continuous_subtype_val.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 M)
  have kr := lt_of_le_of_lt (le_max_left _ _) hk
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast kr.ne'
  let w : ℚ[X] := 1 - C ((k : ℚ)⁻¹) * X
  have w0 : w.eval 0 = 1 := by simp [w]
  have we (z : ℂ) : aeval z w = ((k : ℂ) - z) * (k : ℂ)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ k0]
    rw [mul_comm z]
    simp [w]
  let b' : Bubble ι := ⟨w*b.Q, fun i ↦ w*b.P i, w*b.R⟩
  refine ⟨b', by simp [b', hq], fun i ↦ by simp [b', hp, w0],
    by simp [b', hr, w0], ⟨k, k0, by simp [b', we]⟩, ?_⟩
  let z (p : K) := p.val.val
  have wn (p : K) : aeval (z p) w ≠ 0 := by
    rw [we]
    have hz : ‖z p‖ < ‖(k : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact lt_of_le_of_lt (le_trans (bd _ p.property) (le_max_right _ _)) hk
    exact mul_ne_zero (sub_ne_zero.mpr fun e ↦ hz.ne' (congrArg norm e)) (inv_ne_zero k0)
  have eq (p : K) : b'.val (z p) = b.val (z p) := by
    simp [Bubble.val, b', mul_div_mul_left _ _ (wn p)]
  have mem (p : K) : z p ∈ b'.safe W := by
    obtain ⟨hq', hw⟩ := p.val.property
    exact ⟨by rw [show b'.Q = w*b.Q from rfl, map_mul]; exact mul_ne_zero (wn p) hq',
      by rw [eq]; exact hw⟩
  exact cap.of_factor _ ⟨fun p ↦ ⟨_, mem p⟩, by unfold z; fun_prop⟩
    (fun p ↦ Subtype.ext (eq p))

end OAI.NumberTheory.Transcendence.MumfordTate.M
