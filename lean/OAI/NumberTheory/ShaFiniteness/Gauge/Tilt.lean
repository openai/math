module

public import OAI.NumberTheory.ShaFiniteness.Base
public import OAI.NumberTheory.RankCircuits.Grid.Index
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA

namespace Param
/-- Clip radius in descent. -/
@[money_unfold] def C0 : ℝ := 1e20
/-- Offset range. -/
@[money_unfold] def r0 : ℝ := 64 * C0
end Param

open Param

def tilt (N : ℕ) (i : Fin N) : ℝ :=
  -(r0 * i.val / N)

def bucketStd (N : ℕ) [NeZero N] (k : ℕ) (j : Fin k) : Fin N :=
  ⟨j.val * N / k, by
    have hk : 0 < k := Fin.pos j
    rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm N k]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (NeZero.pos _)⟩

@[internal] def bucket (N : ℕ) [NeZero N] (k : ℕˢ) :
    HFin k ⟶ᵢ fixed (Fin N) :=
  ★(bucketStd N k)

variable {N : ℕ}

lemma tilt_nonpos (i : Fin N) : tilt N i ≤ 0 := by
  rw [tilt, neg_nonpos]
  unfold r0 C0
  positivity

lemma tilt_large (i : Fin N) : -r0 < tilt N i := by
  have : (0:ℝ) < N := by exact_mod_cast Fin.pos i
  rw [tilt, neg_lt_neg_iff, div_lt_iff₀ this]
  gcongr
  · unfold r0 C0; norm_num
  · exact i.isLt

lemma tilt_strictAnti : StrictAnti (tilt N) := by
  intro i j h
  unfold tilt
  have := Fin.pos i
  gcongr
  · unfold r0 C0; norm_num
  · exact h

variable [NeZero N] {k : ℕ}

lemma bucketStd_mono : Monotone (bucketStd N k) := by
  intro i j h
  unfold bucketStd
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

lemma bucketStd_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    (bucketStd N k j).val * k ≤ j.val * N ∧
      j.val * N < ((bucketStd N k j).val + 1) * k := by
  refine ⟨Nat.div_mul_le_self .., ?_⟩
  rw [← Nat.div_lt_iff_lt_mul (Fin.pos j)]
  exact Nat.lt_succ_self _

lemma bucketStd_tilt_bounds (N : ℕ) [NeZero N] (j : Fin k) :
    -(r0 * j.val / k) ≤ tilt N (bucketStd N k j) ∧
      tilt N (bucketStd N k j) ≤ -(r0 * j.val / k) + r0 / N := by
  generalize hi : bucketStd N k j = i
  have h := bucketStd_bounds N j
  rw [hi] at h
  have h₁ : (i.val:ℝ) * k ≤ j.val * N := by exact_mod_cast h.1
  have h₂ : (j.val:ℝ) * N < (i.val + 1 : ℝ) * k := by exact_mod_cast h.2
  have hN := NeZero.pos N
  have hk := Fin.pos j
  have : 0 < r0 := by unfold r0 C0; norm_num
  unfold tilt
  constructor
  · field_simp
    linarith
  · field_simp
    linarith


lemma bucketStd_prod (n : ℕ) (j : Fin (N * n)) :
    bucketStd N _ j = (finProdFinEquiv.symm j).1 := by
  apply Fin.ext
  change j.val * N / (N * n) = j.val / n
  rw [Nat.mul_comm _ N, Nat.mul_div_mul_left _ _ (NeZero.pos N)]

lemma bucketStd_perm (hk : N ∣ k) (p : Equiv.Perm (Fin N)) :
    ∃ e : Equiv.Perm (Fin k), ∀ j, bucketStd N k (e j) = p (bucketStd N k j) := by
  obtain ⟨n, rfl⟩ := hk
  refine ⟨(finProdFinEquiv.symm.trans (p.prodCongr (.refl (Fin n)))).trans finProdFinEquiv,
    fun j ↦ ?_⟩
  simp [bucketStd_prod]

end OAI.NumberTheory.ShaFiniteness
