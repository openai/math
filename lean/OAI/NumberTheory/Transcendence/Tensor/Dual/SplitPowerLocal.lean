module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
public import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Local estimates for split powers

The main estimate: if `f` vanishes to high order at a pair, and a small perturbation is
added to its base point, then `f` remains small through somewhat fewer terms. We gain
the smallness of the perturbation raised to the number of terms lost.

All bounds are in natural log scale. The parameter `c` below is 1 in archimedean estimates,
and may be 0 in nonarchimedean estimates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Finset

/-- A switch: 1 to use general triangle inequalities, or 0 in the ultrametric case. -/
@[expose] def ArchCost (K : Type*) [NormedField K] (c : ℝ) : Prop :=
  c = 1 ∨ (c = 0 ∧ IsUltrametricDist K)

variable {K : Type*} [NormedField K] {c : ℝ}

namespace ArchCost

lemma nonneg (h : ArchCost K c) : 0 ≤ c := by rcases h with rfl | ⟨rfl, _⟩ <;> norm_num

lemma cast (h : ArchCost K c) {z : ℤ} {B : ℝ} (hz : |(z : ℝ)| ≤ exp B) :
    ‖(z : K)‖ ≤ exp (c * B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · rw [one_mul]
    apply le_trans _ hz
    simpa [Int.norm_eq_abs] using norm_zsmul_le z (1 : K)
  · simpa using IsUltrametricDist.norm_intCast_le_one K z

lemma sum (h : ArchCost K c) {ι : Type*} {s : Finset ι} {x : ι → K} {D B : ℝ}
    (hs : s.card ≤ exp D) (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∑ i ∈ s, x i‖ ≤ exp (c * D + B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · apply (norm_sum_le_of_le s hx).trans
    simpa [Real.exp_add] using mul_le_mul_of_nonneg_right hs (Real.exp_pos B).le
  · simpa using
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos B).le hx

lemma add (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x+y‖ ≤ exp (c + B) := by
  let z : Fin 2 → K := ![x,y]
  have h' := h.sum (s := univ) (x := z) (D := 1) (B := B)
    (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (by intro i _; fin_cases i <;> simpa [z])
  simpa [z, Fin.sum_univ_two] using h'

lemma sub (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x-y‖ ≤ exp (c + B) := by
  rw [sub_eq_add_neg]
  exact h.add hx (by simpa using hy)

end ArchCost

lemma expbound_mul {x y : K} {B C : ℝ} (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp C) :
    ‖x*y‖ ≤ exp (B+C) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

lemma expbound_prod {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∏ i ∈ s, x i‖ ≤ exp (s.card * B) := by
  rw [norm_prod, Real.exp_nat_mul, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hx

private lemma expbound_weaken {x : K} {A B : ℝ}
    (hx : ‖x‖ ≤ exp A) (h : A ≤ B) : ‖x‖ ≤ exp B :=
  hx.trans (Real.exp_le_exp.mpr h)

open Polynomial

private lemma powerset_bound {n : ℕ} (s : Finset (Fin n)) (j : ℕ) :
    ((s.powersetCard j).card : ℝ) ≤ exp n := by
  have hc : s.card ≤ n := by simpa using card_le_card (subset_univ s)
  have h : (s.powersetCard j).card ≤ 2^n := by
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) hc)
  apply (show ((s.powersetCard j).card : ℝ) ≤ 2^n by exact_mod_cast h).trans
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) n

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Local step. The error allowance is relative to the upper bound `H`, which helps
absorb archimedean losses in preprocessing the error. -/
lemma norm_splitDot_step [Infinite K] (hc : ArchCost K c)
    {f : (Fin n → I) → ℤ} {a b e : I → K} {D F θ θ' H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (ha : ∀ i, ‖a i‖ ≤ exp H)
    (hb : ∀ i, ‖b i‖ ≤ exp H)
    (hP : 0 ≤ P)
    (he : ∀ i, ‖e i‖ ≤ exp (H-P))
    (hvan : 0 < P → ∀ t : K, PairVanishes f θ' (a - e) (b + t • e))
    {j : ℕ} (hj : (j : ℝ) ≤ θ*n) :
    ‖splitDot f j a b‖ ≤ exp ((c * (D + F + 4) + H - (θ'-θ)*P)*n) := by
  let B := (c + H - (θ'-θ)*P) * n
  have hsub (x) : ‖(a-e) x‖ ≤ exp (c + H) :=
    hc.sub (ha x) (expbound_weaken (he x) (sub_le_self _ hP))
  rw [show a = a-e+e from (sub_add_cancel ..).symm, splitDot_translate]
  apply expbound_weaken (hc.sum (D := n) (B := c*(n*D) + (c*n + (c*n + (c*(F*n)+B))))
    (by simpa using Real.add_one_le_exp n) ?_)
  · unfold B; apply le_of_eq; ring
  intro k hk
  by_cases hk' : 0 < P ∧ (k : ℝ) ≤ θ'*n
  · rw [PairVanishes.rev_dir (hvan hk'.1) k hk'.2, coeff_zero, norm_zero]
    exact (Real.exp_pos _).le
  simp only [coeff_splitDot, Finset.mul_sum, Finset.sum_mul]
  have hd : ((univ : Finset (Fin n → I)).card : ℝ) ≤ exp (n*D) := by
    simpa [Fintype.card_fun, Real.exp_nat_mul] using pow_le_pow_left₀
      (Nat.cast_nonneg _) hD n
  refine hc.sum hd fun i _ ↦ hc.sum (powerset_bound ..) fun s hs ↦
    hc.sum (powerset_bound ..) fun t ht ↦ expbound_mul (hc.cast (hf i)) ?_
  apply expbound_weaken (expbound_mul (expbound_mul
    (expbound_prod fun _ _ ↦ hb _) (expbound_prod fun _ _ ↦ he _))
    (expbound_prod fun _ _ ↦ hsub _))
  obtain ⟨hs, hks⟩ := mem_powersetCard.mp hs
  obtain ⟨ht, hjt⟩ := mem_powersetCard.mp ht
  rw [card_sdiff_of_subset ht, card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card ht), Nat.cast_sub (card_le_card hs), hks, hjt,
    card_univ, Fintype.card_fin]
  have hgain : (θ'-θ)*n*P ≤ ((k:ℝ)-j)*P := by
    rcases hP.eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hk'' : θ'*n < (k:ℝ) := lt_of_not_ge fun h ↦ hk' ⟨hpos,h⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hj,hk'']) hP
  unfold B
  linarith only [hgain, mul_nonneg hc.nonneg (Nat.cast_nonneg (α:=ℝ) k)]

/-- Archimedean separation. A pair with base `a` and direction `Y-a` vanishing to
high order stays a definite distance from an integer point `Y` on which the form does not
vanish. Equivalently the direction may be taken to be `Y`, by `PairVanishes.add_base`. -/
lemma PairVanishes.far {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ} {Y : I → ℤ}
    (h : PairVanishes f θ a ((fun i ↦ (Y i : ℂ)) - a))
    {D F H P : ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hY : ∀ i, |(Y i : ℝ)| ≤ exp H)
    (hne : splitDot f 0 Y 0 ≠ 0)
    (hP : 0 ≤ P) (hgain : D + F + 4 + H < θ*P) :
    ¬ (∀ i, ‖(Y i : ℂ) - a i‖ ≤ exp (H-P)) := by
  intro he
  let y := (Int.castRingHom ℂ) ∘ Y
  have hy (i) : ‖y i‖ ≤ exp H := by simpa [y] using hY i
  have hv (_ : 0 < P) (t : ℂ) : PairVanishes f θ (y-(y-a)) (0 + t • (y-a)) := by
    rw [sub_sub_cancel, zero_add]
    exact h.smul_right _
  have hlo : 1 ≤ ‖splitDot f 0 y 0‖ := by
    rw [show (0 : I → ℂ) = (Int.castRingHom ℂ) ∘ (0 : I → ℤ) by ext; simp,
      ← map_splitDot, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  apply not_lt_of_ge hlo
  apply lt_of_le_of_lt <| norm_splitDot_step (θ := 0) (e := y-a)
    (Or.inl rfl) hD hf hy (fun _ ↦ by simpa using (Real.exp_pos H).le)
    hP he hv (by simp)
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith only [hgain]) (by exact_mod_cast hn)

end OAI.NumberTheory.Transcendence.Tensor.Dual
