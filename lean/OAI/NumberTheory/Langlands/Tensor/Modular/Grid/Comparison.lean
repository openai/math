module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Balance
public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Slot
import OAI.NumberTheory.Langlands.Tensor.Modular.Packing

/-!
# Strong comparison from modular comparison

See Defs for the dictionary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

open Filter

variable {α β X : Type} {A : Format X α} {B : Format X β}
  {t : α → K} {u : β → K}

theorem zero : Strong A 0 B u := by
  intro _ _ _ _
  refine ⟨1, 1, zero_lt_one, ?_⟩
  intro ι _ _ n hn
  apply Make.error
  intro a
  rw [tpi, finprod_eq_prod_of_fintype,
    Finset.prod_eq_zero (Finset.mem_univ (Classical.ofNonempty : ι))]
  · exact Error.zero
  · rw [tpow, tpi, finprod_eq_prod_of_fintype]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn _⟩) rfl

private theorem sum_large {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (h : ∀ i, 1 ≤ f i) : 1 ≤ ∑ i, f i :=
  (h Classical.ofNonempty).trans (Finset.single_le_sum (fun i _ => zero_le_one.trans (h i))
    (Finset.mem_univ _))

variable [NumberField K] [Finite α] [Finite β]

private theorem base (ht : ∀ a, IsIntegral ℤ (t a))
    (hu : ∀ a, IsIntegral ℤ (u a)) (p : ℝ) :
    ∃ C, 1 ≤ C ∧ p ≤ C ∧ Fits α C ∧ (∀ a, Bits (t a) C) ∧
      Fits β (C/2) ∧ ∀ a, Bits (u a) (C/2) := by
  obtain ⟨a, a0, ha⟩ := exists_fits α
  obtain ⟨b, b0, hb⟩ := exists_fits β
  obtain ⟨c, c0, hc⟩ := exists_bits t ht
  obtain ⟨d, d0, hd⟩ := exists_bits u hu
  refine ⟨1+|p|+a+c+2*(b+d), ?_, ?_, ha.mono ?_, fun x => (hc x).mono ?_,
    hb.mono ?_, fun x => (hd x).mono ?_⟩
  all_goals linarith [abs_nonneg p, le_abs_self p]

variable [Finite X] [Nonempty X]

/-- Modular comparison gives blocked witnesses in the strong sense. -/
theorem strong (ht : ∀ a, IsIntegral ℤ (t a))
    (hu : ∀ a, IsIntegral ℤ (u a))
    (h : Modular (Test.mk A t) (Test.mk B u)) :
    Strong A t B u := by
  by_cases nu : u = 0
  · rw [Test.mk_eq_zero.mpr nu] at h
    rw [Test.mk_eq_zero.mp (of_right_zero h)]
    exact zero
  obtain ⟨p, _, split⟩ := Side.split K
  obtain ⟨M, hM, red⟩ := exists_reduce K
  obtain ⟨C, hC, hp, size, bit, fits, bits⟩ := base ht hu p
  have cpos : 0 < C := by linarith
  intro c hc ε he
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ ε = 3*r := ⟨ε/3, by positivity, by ring⟩
  obtain ⟨L, hL, slope⟩ : ∃ L : ℝ, 2 ≤ L ∧ 2*C+c+2*r ≤ L*r :=
    ⟨_, le_max_left _ _, (div_le_iff₀ hr).mp (le_max_right _ _)⟩
  have blocks := block h.relation nu hL hr hC size bit fits bits
  obtain ⟨N, ok⟩ := eventually_atTop.mp
    (blocks.and ((eventually_ge_atTop 1).and (slack hr 1)))
  refine ⟨M+c+3*r+C, N, by positivity, ?_⟩
  intro ι _ _ n hn m
  obtain ⟨D⟩ := deck_grid fun i => (ok _ (hn i)).1
  rw [← Finset.mul_sum, ← Finset.mul_sum] at D
  have hm : 1 ≤ m := sum_large fun i => by exact_mod_cast (ok _ (hn i)).2.1
  have rm : 1 ≤ r*m := by
    rw [show r*m = _ from Finset.mul_sum ..]
    exact sum_large fun i => by simpa using (ok _ (hn i)).2.2
  have mp : 0 < m := by linarith
  rw [mul_assoc, neg_mul]
  apply D.make rm (by linarith)
  · change 2*(C*m) + c*m + 2*(r*m) ≤ L*(r*m)
    linarith [mul_le_mul_of_nonneg_right slope mp.le]
  · intro x
    obtain ⟨z, eq, hz⟩ := split x
    exact ⟨z, eq, fun s => (hz s).mono (hp.trans (le_mul_of_one_le_right cpos.le hm))⟩
  · intro x
    obtain ⟨y, hy, err⟩ := red (c*m+3*(r*m)+C*m) (by positivity) x
    exact ⟨y, hy.mono (by linarith [le_mul_of_one_le_right hM hm]), err⟩

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
