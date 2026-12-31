module

public import OAI.NumberTheory.Langlands.Tensor.Gates.Bounded

/-!
# Composing modular comparisons
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β γ : Type} {A : Format X α} {B : Format X β} {C : Format X γ}

theorem Format.IsFull.pow (h : A.IsFull) (n : ℕ) : (A.pow n).IsFull := by
  intro x a b
  choose c hc hc' using fun i => h x (a i) (b i)
  exact ⟨c, hc, fun y hy i => hc' i y hy⟩

theorem Test.exists_full [Finite X] [Zero K] (x : Test X K) :
    ∃ (α : Type) (_ : Finite α) (A : Format X α), A.IsFull ∧ ∃ t, x = Test.mk A t := by
  induction x using Test.ind_legs
  exact ⟨_, inferInstance, _, Format.isFull_legs id, _, rfl⟩

variable [Field K]

theorem tpow_smul (c : K) (t : α → K) (n : ℕ) :
    tpow (c • t) n = c^n • tpow t n := by
  funext a
  simp [tpow, tpi, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]

namespace Modular

open Filter

variable {t : α → K} {u : β → K} {v : γ → K} {d b r : ℝ}

/-- Finite-type presentation of one approximation step. -/
theorem approx_iff :
    Approx A t B u d b r ↔
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Gates B A K),
      Fits ι r ∧ (∀ i, (g i).Bounded b) ∧
        ∀ a, Error ((t - ∑ i, (g i).apply u) a) d := by
  constructor
  · rintro ⟨ι, _, g, hr, hb, hd⟩
    let := Fintype.ofFinite ι
    exact ⟨ι, inferInstance, g, hr, hb, by simpa [finsum_eq_sum_of_fintype] using hd⟩
  · rintro ⟨ι, _, g, hr, hb, hd⟩
    exact ⟨ι, inferInstance, g, hr, hb, by simpa [finsum_eq_sum_of_fintype] using hd⟩

section

variable [CharZero K] {d' b' r' c : ℝ}

theorem Approx.mono (h : Approx A t B u d b r)
    (hd : d ≤ d') (hb : b ≤ b') (hr : r ≤ r') :
    Approx A t B u d' b' r' := by
  obtain ⟨ι, _, g, hf, hg, he⟩ := approx_iff.mp h
  exact approx_iff.mpr ⟨ι, inferInstance, g, hf.mono hr, fun i => (hg i).mono hb,
    fun a => (he a).mono hd⟩

theorem bits_tpow (h : ∀ i, Bits (t i) b) (n : ℕ) (i) :
    Bits (tpow t n i) (b*n) := by
  rw [mul_comm]
  simpa [tpow, tpi] using Bits.finprod_const (fun j => h (i j))

theorem Bits.pow {x : K} (h : Bits x b) (n : ℕ) : Bits (x^n) (b*n) := by
  rw [mul_comm]
  simpa using Bits.prod_const (s := Finset.range n) (fun _ _ => h)

variable [Finite X] [Nonempty X] [Finite β]

theorem Approx.of_smul {z : K} (hc : 0 ≤ c) (hz : Bits z c)
    (h : Approx A t B (z • u) d b r) : Approx A t B u d (c+b) r := by
  obtain ⟨ι, _, g, hf, hg, he⟩ := approx_iff.mp h
  exact approx_iff.mpr ⟨ι, inferInstance, fun i => (g i).scale z, hf,
    fun i => (hg i).scale hc hz, by simpa [Gates.apply_smul, Gates.scale_apply] using he⟩

variable [Finite γ]

theorem Approx.trans (h : Approx A t B u d b r) (k : Approx B u C v d' b' r')
    (full : B.IsFull) (size : Fits β c)
    (enough : r + (c+(Nat.card X * b + d')) ≤ d) :
    Approx A t C v (d+1) (c+(b+b')) (r+r') := by
  obtain ⟨ι, _, g, h₁, h₂, h₃⟩ := approx_iff.mp h
  obtain ⟨κ, _, f, k₁, k₂, k₃⟩ := approx_iff.mp k
  choose p hp eq using fun i j => (h₂ i).compose (k₂ j) full size
  refine approx_iff.mpr ⟨ι × κ, inferInstance, fun z => p z.1 z.2, h₁.prod k₁,
    fun z => hp _ _, fun a => ?_⟩
  let e := u - ∑ j, (f j).apply v
  have rewrite :
      t - ∑ z : ι × κ, (p z.1 z.2).apply v =
        (t - ∑ i, (g i).apply u) + ∑ i, (g i).apply e := by
    simp [Fintype.sum_prod_type, eq, e, Gates.apply_sub, Gates.apply_sum,
      Finset.sum_sub_distrib]
  rw [rewrite, Pi.add_apply, Finset.sum_apply]
  apply (h₃ a).add
  exact (Error.sum (cost := fun _ => _) (fun i _ => (h₂ i).apply_error size k₃ a)
    (h₁.total _)).mono enough

theorem Relation.trans (h : Relation A t B u) (k : Relation B u C v)
    (full : B.IsFull) : Relation A t C v := by
  intro d hd ε hε
  obtain ⟨c, hc, size⟩ := exists_fits β
  obtain ⟨b, hb, e⟩ := h (d+1) (by linarith) (ε/2) (by positivity)
  let d' := ε/2+c+Nat.card X * b+(d+1)
  obtain ⟨b', hb', e'⟩ := k d' (by unfold d'; positivity) (ε/2) (by positivity)
  refine ⟨c+(b+b'), by positivity, ?_⟩
  filter_upwards [e, e', eventually_ge_atTop 1] with n hn hn' hn1
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  exact (hn.trans hn' (full.pow n) (size.pow n) (by unfold d'; linarith)).mono
    (by linarith) (by linarith) (by linarith)
end

theorem trans [CharZero K] [Finite X] [Nonempty X] {x y z : Test X K}
    (h : Modular x y) (k : Modular y z) : Modular x z := by
  intro α γ _ _ A C t v e e'
  obtain ⟨β, _, B, full, u, rfl⟩ := y.exists_full
  exact (h e rfl).trans (k rfl e') full

theorem Relation.of_smul [NumberField K] [Finite X] [Nonempty X] [Finite β]
    {z : K} (hz : IsIntegral ℤ z)
    (h : Relation A t B (z • u)) : Relation A t B u := by
  obtain ⟨c, hc, bit⟩ := exists_bits (fun _ : Unit => z) (fun _ => hz)
  intro d hd ε hε
  obtain ⟨b, hb, e⟩ := h d hd ε hε
  refine ⟨c+b, by positivity, ?_⟩
  filter_upwards [e] with n hn
  rw [add_mul]
  exact Approx.of_smul (by positivity) ((bit ()).pow n) (by rwa [tpow_smul] at hn)

end Modular
end OAI.NumberTheory.Langlands.Tensor
