module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-! # Support yields power inclusions -/

@[expose] public section
noncomputable section

open Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

section

variable {X : Scheme} {I J : X.IdealSheafData}

lemma FG.exists_pow_le_on (hf : I.FG) (h : J.support ≤ I.support)
    {s : Set X} (hc : IsCompact s) :
    ∃ n : ℕ, ∀ x ∈ s, (I.stalk x)^n ≤ J.stalk x := by
  refine compact_directed hc _ (Monotone.directed_le ?_) ?_
  · intro m n hmn y hy
    exact (Ideal.pow_le_pow_right hmn).trans hy
  · intro x _
    rw [le_support_iff_le_vanishingIdeal, vanishingIdeal_support] at h
    have hx := stalk_mono h x
    rw [stalk_radical] at hx
    obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hx (hf.fg_stalk x)
    exact ⟨n, ((hf.fgAt x).pow n).eventually_le (J.qcAt_stalk x) hn⟩

lemma FG.exists_pow_le [CompactSpace X] (hf : I.FG) (h : J.support ≤ I.support) :
    ∃ n : ℕ, I^n ≤ J := by
  simpa [le_iff_stalk] using hf.exists_pow_le_on h isCompact_univ

end

open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} {I : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

lemma exists_pow_mem_line [CompactSpace X] (hs : L.Reg s)
    (hv : ∀ x ∈ I.support, ¬ IsUnit (s x)) :
    ∃ n : ℕ, ∀ x, s x ^ n ∈ I.stalk x := by
  obtain ⟨J,e⟩ := exists_ideal_line hs
  have h : I.support ≤ J.support := fun x hx ↦ by
    rw [mem_support_iff_stalk_ne_top, e, Ne, Ideal.span_singleton_eq_top]
    exact hv x hx
  obtain ⟨n,hn⟩ := (fg_line hs e).exists_pow_le h
  rw [le_iff_stalk] at hn
  simp only [stalk_pow, e, Ideal.span_singleton_pow] at hn
  exact ⟨n, fun x ↦ hn x (Ideal.subset_span (Set.mem_singleton _))⟩

open scoped nonZeroDivisors

/-- A unit locus remains such after subtracting a divisor avoiding it,
at least if one first passes to a high multiple. -/
lemma eventually_exists_subtract [CompactSpace X] (hs : L.Reg s)
    (ht : M.Reg t) (hr : ∀ x, t x ∈ (X.Os x)⁰)
    (hv : ∀ x, IsUnit (s x) → IsUnit (t x)) :
    ∀ᶠ n : ℕ in atTop, ∃ u : X.Raw, (M⁻¹ * L ^ n).Reg u ∧
      t * u = s ^ n ∧ ∀ x, IsUnit (u x) ↔ IsUnit (s x) := by
  obtain ⟨J,e⟩ := exists_ideal_line ht
  obtain ⟨m,hm⟩ := exists_pow_mem_line (I := J) hs (fun x hx ↦ by
    rw [mem_support_iff_stalk_ne_top, e, Ne, Ideal.span_singleton_eq_top] at hx
    exact mt (hv x) hx)

  simp only [e, Ideal.mem_span_singleton] at hm
  choose v ev using hm
  have eq : t * v = s ^ m := funext fun x ↦ (ev x).symm
  filter_upwards [eventually_gt_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have eu : t * (v * s ^ k) = s ^ (m+k) := by rw [← mul_assoc, eq, pow_add]
  refine ⟨_,ht.div hr ?_,eu,fun x ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩⟩
  · rw [eu,mul_inv_cancel_left]
    exact hs.pow _
  · have : IsUnit (s x ^ k) := isUnit_of_mul_isUnit_right h
    obtain _|k := k
    · omega
    rw [pow_succ] at this
    exact isUnit_of_mul_isUnit_right this
  · apply isUnit_of_mul_isUnit_right (x := t x)
    rw [← Pi.mul_apply, eu, Pi.pow_apply]
    exact h.pow _

end AlgebraicGeometry.Scheme.IdealSheafData
