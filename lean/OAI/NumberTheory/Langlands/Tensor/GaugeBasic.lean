module

public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Sparse
import OAI.NumberTheory.Langlands.Tensor.Tariff.Euclidean

/-! # Basic gauge bounds -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α : Type} [Field K] [Finite α]

open scoped ComplexConjugate
open Tariff

/-- Duality bound. -/
theorem Tariff.vec_le_of_dot (τ : Tariff K) {t : α → K} {a}
    (h : ∀ u, τ.charge (∑ᶠ i, t i * u i) ≤ a + τ.vec u) :
    τ.vec t ≤ a := by
  classical
  let := Fintype.ofFinite α
  cases τ with
  | finite v hv c hc =>
    rw [Tariff.vec_le_nonarch _ rfl]
    intro i
    specialize h (fun j => if j = i then 1 else 0)
    rw [Tariff.vec_single _ i _ (fun _ ne => ite_eq_right ne)] at h
    simpa [finsum_eq_sum_of_fintype] using h
  | infinite σ c hc =>
    let τ := Tariff.infinite σ c hc
    let u i := conj (σ (t i))
    have eu (z : ℂ) : euclidean (fun _ : Unit => z) = ‖z‖ := by
      simp [euclidean, finsum_eq_sum_of_fintype]
    have e := euclidean_test σ (Matrix.of fun (_ : Unit) i => t i)
      (τ.size a) (τ.size_nonneg a) (by
        intro r
        specialize h r
        rw [Tariff.charge_le_iff, Tariff.size_add, Tariff.size_vec] at h
        simp only [Matrix.of_apply, eu]
        simpa [finsum_eq_sum_of_fintype, Tariff.abs, Tariff.vecNorm] using h) u
    have eu' : euclidean u = euclidean (σ ∘ t) := by simp [u, euclidean]
    have dot : ∑ᶠ i, σ (t i) * u i = ↑(euclidean (σ ∘ t)^2 : ℝ) := by
      rw [euclidean_sq]
      simp only [finsum_eq_sum_of_fintype, Complex.ofReal_sum, u, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Function.comp_apply]
    simp only [Matrix.of_apply, eu, dot, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (euclidean _)), eu'] at e
    rw [Tariff.vec_le_iff]
    rcases (euclidean_nonneg (σ ∘ t)).eq_or_lt with hz | hp
    · change euclidean (σ ∘ t) ≤ τ.size a
      rw [← hz]; exact τ.size_nonneg _
    · exact le_of_mul_le_mul_right (by simpa only [Tariff.vecNorm, sq] using e) hp

namespace Price.MatrixLaw

variable {τ : Tariff K} {p : Price X K} [Nonempty X]

private theorem scalar_le (hp : p.MatrixLaw τ) (a b : K) :
    p.eval .triv (fun _ : Unit => a*b) ≤ p.eval .triv (fun _ : Unit => b) + τ.charge a := by
  let x := Classical.arbitrary X
  let M : Matrix Unit Unit K := .of fun _ _ => a
  have e : onVec M (fun _ => b) = fun _ => a*b := by
    funext; simp [onVec, finsum_eq_sum_of_fintype, M]
  rw [← e, Subsingleton.elim Format.triv (Format.single (α := Unit) x)]
  exact ((hp.matrix x M).eval _).trans (add_le_add_right ( (τ.op_le_vec M).trans_eq
    (τ.vec_single ((),()) _ (fun i h => (h (Subsingleton.elim ..)).elim))) _)

theorem scalar_eq (hp : p.MatrixLaw τ) (hp1 : p 1 = 0) (a : K) :
    p.eval .triv (fun _ : Unit => a) = τ.charge a := by
  change p.eval .triv (fun _ : Unit => 1) = 0 at hp1
  refine le_antisymm (by simpa only [mul_one, hp1, zero_add] using hp.scalar_le a 1) ?_
  by_cases ha : a = 0
  · rw [ha, charge_zero]; exact bot_le
  · have h := hp.scalar_le a⁻¹ a
    rw [inv_mul_cancel₀ ha, hp1] at h
    have := add_le_add_left h (τ.charge a)
    rwa [zero_add, add_assoc, ← charge_mul, inv_mul_cancel₀ ha, charge_one, add_zero] at this

theorem zero_eq_bot (hp : p.MatrixLaw τ) (hp1 : p 1 = 0) : p 0 = ⊥ := by
  rw [← charge_zero τ, ← hp.scalar_eq hp1, eval]
  congr 1
  exact (Test.mk_zero _).symm

theorem spike_eq (hp : p.MatrixLaw τ) (hp1 : p 1 = 0) (A : Format X α)
    (t : α → K) (i) (h : ∀ j ≠ i, t j = 0) :
    p.eval A t = τ.charge (t i) :=
  (p.eval_spike_base A t i h).trans (hp.scalar_eq hp1 _)

theorem entry_le_of_unit (hp : p.MatrixLaw τ) (hp1 : p 1 = 0) (A : Format X α)
    (t : α → K) (i) :
    τ.charge (t i) ≤ p.eval A t := by
  have h := hp.mask (A := A) (.singleton i) t
  rw [hp.spike_eq hp1 _ _ i (fun j h => by simp [h])] at h
  simpa using h

theorem ne_bot (hp : p.MatrixLaw τ) (hp1 : p 1 = 0) {x} (hx : x ≠ 0) : p x ≠ ⊥ := by
  induction x using Test.ind with
  | _ A t =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt Test.mk_eq_zero.mpr hx)
    exact ((bot_lt_iff_ne_bot.mpr (mt τ.charge_eq_bot.mp hi)).trans_le
      (hp.entry_le_of_unit hp1 A t i)).ne'

theorem single_eq (hp : p.MatrixLaw τ) (hp1 : p 1 = 0) (x : X) (t : α → K) :
    p.eval (.single x) t = τ.vec t := by
  apply le_antisymm
  · let M : Matrix α Unit K := .of fun i _ => t i
    have h := (hp.matrix x M).eval (fun _ => 1)
    have e : onVec M (fun _ => 1) = t := by
      ext; simp [onVec, M, finsum_eq_sum_of_fintype]
    rw [e, Subsingleton.elim (Format.single (α := Unit) x) Format.triv,
        hp.scalar_eq hp1, charge_one, zero_add] at h
    exact h.trans ((τ.op_le_vec M).trans_eq (τ.vec_equiv (Equiv.prodPUnit _) (fun _ => rfl)))

  · apply τ.vec_le_of_dot
    intro u
    let M : Matrix Unit α K := .of fun _ i => u i
    have h := (hp.matrix x M).eval t
    have e : onVec M t = fun _ => ∑ᶠ i, t i * u i := by
      exact funext fun _ => finsum_congr (fun _ => mul_comm ..)
    rw [e, Subsingleton.elim (Format.single (α := Unit) x) Format.triv,
        hp.scalar_eq hp1] at h
    exact h.trans (add_le_add_right ((τ.op_le_vec M).trans_eq
      (τ.vec_equiv (Equiv.punitProd _) (fun _ => rfl))) _)

end Price.MatrixLaw

/-- Balanced binary estimate when the number of terms is bounded
by a power of two. -/
theorem crude_sum {M : Type*} [AddCommMonoid M] (f : M → WithBot ℝ) (c : ℝ)
    (h0 : f 0 = ⊥) (h : ∀ x y, f (x + y) ≤ max (f x) (f y) + ↑c)
    {ι : Type*} (t : ι → M) (s : Finset ι) (k : ℕ) (hk : s.card ≤ 2 ^ k)
    {a} (ha : ∀ i ∈ s, f (t i) ≤ a) :
    f (∑ i ∈ s, t i) ≤ a + ↑(k * c : ℝ) := by
  classical
  induction k generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, WithBot.coe_zero, add_zero]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty, h0]; exact bot_le
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hk hs.card_pos)
    rw [Finset.sum_singleton]
    exact ha i (Finset.mem_singleton_self _)
  | succ k ih =>
    obtain ⟨l,hls,hcl⟩ := Finset.exists_subset_card_eq (s := s) (min_le_right (2 ^ k) _)
    have hl : l.card ≤ 2 ^ k := hcl.trans_le (min_le_left ..)
    have hr : (s \ l).card ≤ 2 ^ k := by
      rw [Finset.card_sdiff_of_subset hls, hcl]
      rw [pow_succ] at hk
      omega
    rw [← Finset.sum_sdiff hls, Nat.cast_succ, add_mul, one_mul,
      WithBot.coe_add, ← add_assoc]
    exact (h ..).trans (add_le_add_left (max_le
      (ih _ hr (fun _ m => ha _ (Finset.mem_sdiff.mp m).1))
      (ih _ hl (fun _ m => ha _ (hls m)))) _)

namespace Price.Gauge

variable [Nonempty X] {p : Price X K} {τ : Tariff K} {c : Finset X → ℝ}

theorem zero (hp : p.Gauge τ c) : p 0 = ⊥ := hp.zero_eq_bot hp.unit

theorem finite (hp : p.Gauge τ c) {x} (hx : x ≠ 0) : p x ≠ ⊥ := hp.ne_bot hp.unit hx

omit [Nonempty X] in
theorem crude_eval (hp : p.Gauge τ c) {s : Finset X} (hs : s.Nonempty)
    {A : Format X α} (hA : A.On s) (t u : α → K) :
    p.eval A (t + u) ≤ max (p.eval A t) (p.eval A u) + ↑(c s) := by
  simpa only [mul_one, eval] using hp.crude s hs A hA t u 1

theorem crude_eval_sum (hp : p.Gauge τ c) {s : Finset X} (hs : s.Nonempty)
    {A : Format X α} (hA : A.On s) {ι : Type*} (t : ι → α → K) (u : Finset ι)
    (k : ℕ) (hk : u.card ≤ 2 ^ k) {a} (ha : ∀ i ∈ u, p.eval A (t i) ≤ a) :
    p.eval A (∑ i ∈ u, t i) ≤ a + ↑(k * c s : ℝ) :=
  crude_sum (p.eval A) (c s) (by rw [eval, Test.mk_zero, hp.zero])
    (hp.crude_eval hs hA) t u k hk ha

theorem bounded (τ : Tariff K) (c : Finset X → ℝ) (x : Test X K) :
    ∃ a : WithBot ℝ, ∀ p : Price X K, p.Gauge τ c → p x ≤ a := by
  classical
  induction x using Test.ind with
  | @h α _ A t =>
    let := Fintype.ofFinite α
    let k := Fintype.card α
    let s := insert (Classical.arbitrary X) A.support
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hA : A.On s := A.on_support.mono (Finset.subset_insert ..)
    let spike (i j : α) := if j = i then t i else 0
    have e : ∑ i, spike i = t := by
      ext j
      simp [Finset.sum_apply, spike]
    refine ⟨τ.vec t + ↑(k * c s : ℝ), fun p hp => ?_⟩
    simpa only [eval, e] using hp.crude_eval_sum hs hA spike Finset.univ k
      (by rw [Finset.card_univ]; exact (Nat.lt_two_pow_self).le)
      (a := τ.vec t) (fun i _ => by
        rw [hp.spike_eq hp.unit _ _ i (fun _ ne => ite_eq_right ne)]
        simpa only [spike, ↓reduceIte] using τ.charge_le_vec t i)

end Price.Gauge
end OAI.NumberTheory.Langlands.Tensor
