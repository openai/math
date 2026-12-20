module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Places
public import OAI.NumberTheory.RankCircuits.Analytic.Box
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


variable [NumberField K]

omit [NumberField K] in
lemma har_pow (σ : Arch K) (k : ℕ) (x : 𝓞 K) :
    har σ (2^k * x) = (2:ℝ)^k * har σ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, two_mul, map_add, ih, pow_succ]; ring

def residues (K : Type) [Field K] [NumberField K] (k : ℕ) :=
  Ideal.span ({2^k} : Set (𝓞 K))

def Parcel (K : Type) [Field K] [NumberField K] (k : ℕ) :=
  𝓞 K ⧸ residues K k

namespace Parcel

variable {k : ℕ}

lemma count : Nat.card (Parcel K k) = (2^k)^(finrank ℚ K) := by
  change Ideal.absNorm (residues K k) = _
  simpa [residues, RingOfIntegers.rank] using
    Ideal.absNorm_span_natCast (S := 𝓞 K) (2^k)

instance : Finite (Parcel K k) := Nat.finite_of_card_ne_zero (by rw [count]; positivity)
instance : Nonempty (Parcel K k) := by unfold Parcel; infer_instance

lemma small (s : Parcel K k) :
    ∃ p : 𝓞 K, Ideal.Quotient.mk (residues K k) p = s ∧
      ∀ σ : Arch K, ‖σ p‖ ≤ 2^k * HR.rad K := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨y, hy⟩ := HR.exists_har_close (fun σ => har σ x / 2^k)
  refine ⟨x - 2^k*y, Eq.trans ?_ hx, ?_⟩
  · apply Ideal.Quotient.eq.mpr
    rw [residues, Ideal.mem_span_singleton]
    exact ⟨-y, by ring⟩
  suffices h : ∀ σ, |har σ (x - 2^k*y)| ≤ 2^k * HR.rad K from
    fun σ => norm_le_har (h σ) (h _)
  intro σ
  rw [map_sub, har_pow, abs_sub_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hy σ) (by positivity))
  field_simp
  rw [abs_div, abs_of_pos (show 0 < (2:ℝ)^k by positivity),
    mul_div_cancel₀ _ (by positivity)]

def val (s : Parcel K k) := (small s).choose

lemma size (s : Parcel K k) :
    ∀ σ : Arch K, ‖σ s.val‖ ≤ 2^k * HR.rad K :=
  (small s).choose_spec.2

lemma recover (s t : Parcel K k) (h : 2^k ∣ s.val - t.val) : s = t :=
  (small s).choose_spec.1.symm.trans ((Ideal.Quotient.eq.mpr
    (Ideal.mem_span_singleton.mpr h)).trans (small t).choose_spec.1)

end Parcel

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
