module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Branches
import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Binom
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Small-divisor estimates for cyclic radical products

For nonarchimedean absolute values we control the coefficients of the cyclic
binomial product. A vanishing higher forward difference of the exponents
modulo the orbit length bounds the small-divisor loss.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

open PowerSeries
open Real (exp log)
open OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

variable {N : ℕ} [NeZero N] {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)

omit [NeZero N] in
public lemma norm_choose (j : ℤ) (h : ℕ) :
    ‖((Ring.choose ((j:ℚ)/N) h : ℚ) : ℂ)‖ ≤ exp (|(j:ℝ)|/N + h) := by
  change ‖Rat.castHom ℂ (Ring.choose _ _)‖ ≤ _
  rw [Ring.map_choose, map_div₀, map_intCast, map_natCast]
  simpa using OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.norm_choose ((j:ℂ)/N) h

include hv

public lemma finite_choose (j : ℤ) (h : ℕ) :
    v ((Ring.choose ((j:ℚ)/N) h : ℚ) : ℂ) ≤ exp (-2 * h * log (v N)) := by
  have hc : Cleared ⊥ N ((j:ℚ)/N) := by
    unfold Cleared
    rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne N)]
    exact intCast_mem _ _
  obtain ⟨a,ha⟩ := (choose_cleared ⊥ hc h).mem_bot
  have he := congrArg (Rat.castHom ℂ) ha
  rw [map_mul, map_natCast, map_intCast, Rat.coe_castHom, Nat.cast_pow] at he
  rw [show -2 * (h:ℝ) * log (v N) = -((↑(2*h:ℕ):ℝ) * log (v N)) by push_cast; ring,
      Real.exp_neg, ← one_div, le_div_iff₀' (by positivity)]
  rw [Real.exp_nat_mul, Real.exp_log (v.pos (by exact_mod_cast NeZero.ne N)),
      ← map_pow, ← map_mul, he]
  exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) v.map_neg

/-! ## Completing a trunk -/

private def Slope (v : AbsoluteValue ℂ ℝ) (s : ℝ) (f : ℂ⟦X⟧) : Prop :=
  ∀ h : ℕ, v (coeff h f) ≤ exp (h * s)

variable {s : ℝ} {f g : ℂ⟦X⟧}

omit hv in
private lemma slope_one : Slope v s 1 := by
  intro h
  rw [coeff_one]
  split
  · subst h; simp
  · rw [map_zero]; positivity

omit hv in
private lemma Slope.mono (hf : Slope v s f) {s' : ℝ} (h : s ≤ s') : Slope v s' f :=
  fun n => (hf n).trans (by gcongr)

private lemma Slope.sub (hf : Slope v s f) (hg : Slope v s g) : Slope v s (f-g) := by
  intro h
  rw [map_sub, sub_eq_add_neg]
  exact (hv _ _).trans (max_le (hf h) (by rw [v.map_neg]; exact hg h))

private lemma sum_le {ι : Type} {S : Finset ι} {F : ι → ℂ} {a : ℝ}
    (h : ∀ i ∈ S, v (F i) ≤ exp a) : v (∑ i ∈ S, F i) ≤ exp a := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.sum_empty, map_zero]; positivity
  obtain ⟨i,hi,h'⟩ := hv.finset_image_add_of_nonempty F hS
  exact h'.trans (h i hi)

private lemma Slope.mul (hf : Slope v s f) (hg : Slope v s g) : Slope v s (f*g) := by
  intro h
  rw [coeff_mul]
  apply sum_le hv
  intro ij hij
  rw [map_mul, ← Finset.mem_antidiagonal.mp hij, Nat.cast_add, add_mul, Real.exp_add]
  exact mul_le_mul (hf _) (hg _) (v.nonneg _) (by positivity)

private lemma Slope.pow (hf : Slope v s f) (k : ℕ) : Slope v s (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact slope_one
  | succ k ih => rw [pow_succ]; exact ih.mul hv hf

omit [NeZero N] in
private lemma rebate : 0 ≤ -log (v N) :=
  neg_nonneg.mpr (Real.log_nonpos (v.nonneg _)
    (hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)))

private lemma binom_step (hf : Slope v s f) (Xf : X ^ N ∣ f) :
    ∃ g : ℂ⟦X⟧, Slope v (s + 2 * (-log (v N)) / N) g ∧
      constantCoeff g = 1 ∧ g ^ N * (1 + f) = 1 := by
  have cf : constantCoeff f = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using X_pow_dvd_iff.mp Xf 0 (NeZero.pos _)
  let B := PowerSeries.binomialSeries ℂ ((↑(-1:ℤ):ℚ)/N)
  have hsub : HasSubst f := HasSubst.of_constantCoeff_zero cf
  let k := PowerSeries.substAlgHom (R := ℂ) hsub
  refine ⟨k B, ?_, ?_, ?_⟩
  · intro h
    rw [show k B = subst f B by rw [← coe_substAlgHom hsub],
        coeff_subst' hsub, finsum_eq_sum _ (coeff_subst_finite' hsub _ _)]
    apply sum_le hv
    intro i _
    by_cases hhi : h < N * i
    · have Xfi : X ^ (N*i) ∣ f ^ i := by rw [pow_mul]; exact pow_dvd_pow_of_dvd Xf _
      rw [X_pow_dvd_iff.mp Xfi _ hhi, smul_zero, map_zero]; positivity
    have npos : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    simp only [B, binomialSeries_coeff, Rat.smul_def, mul_one, smul_eq_mul, map_mul]
    apply (mul_le_mul (finite_choose hv _ _) (hf.pow hv i h)
      (v.nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp, mul_add, add_comm _ ((h:ℝ)*s), add_le_add_iff_left,
        ← mul_div_assoc]
    apply (le_div_iff₀ npos).mpr
    have : (N:ℝ) * i ≤ h := by exact_mod_cast le_of_not_gt hhi
    nlinarith [mul_le_mul_of_nonneg_right this (rebate (N := N) hv)]
  · rw [show k B = subst f B by rw [← coe_substAlgHom hsub],
        ← coeff_zero_eq_constantCoeff_apply, coeff_subst' hsub, finsum_eq_single _ 0]
    · simp [B]
    intro i hi
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow, cf, zero_pow hi, smul_zero]
  · have E : B ^ N * (1 + X) = 1 := by
      unfold B
      rw [binomialSeries_pow, div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N)]
      have E : PowerSeries.binomialSeries ℂ (1:ℚ) = 1 + X := by
        simpa using (binomialSeries_nat (R := ℚ) (A := ℂ) 1)
      rw [← E, ← binomialSeries_add]
      simp
    have E' := congrArg k E
    rwa [map_mul, map_pow, map_add, map_one, show k X = f from substAlgHom_X hsub] at E'

private lemma complete
    (cf : constantCoeff f = 1)
    (hf : ∀ h < N, v (coeff h f) ≤ exp (h*s))
    (hg : Slope v s g) (hfg : f ^ N * g = 1) :
    Slope v (s + 2 * (-log (v N)) / N) f := by
  let t : ℂ⟦X⟧ := trunc N f
  have ct (i : ℕ) : coeff i t = if i < N then coeff i f else 0 := by
    simp [t, coeff_trunc]
  have ct0 : constantCoeff t = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ct, ite_eq_left (NeZero.pos N),
      coeff_zero_eq_constantCoeff_apply, cf]
  have ht : Slope v s t := by
    intro h
    rw [ct]
    split
    · exact hf _ ‹_›
    · rw [map_zero]; positivity
  let u := t ^ N * g - 1
  have hu : Slope v s u := ((ht.pow hv N).mul hv hg).sub hv slope_one
  have Xu : X ^ N ∣ u := by
    unfold u
    rw [← hfg, ← sub_mul]
    apply dvd_mul_of_dvd_left
    apply dvd_trans _ (sub_dvd_pow_sub_pow t f N)
    exact X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, ct, ite_eq_left hi, sub_self]
  obtain ⟨b,hb,cb,hbu⟩ := binom_step hv hu Xu
  have eq : b * t = f := by
    have ec : constantCoeff (b*t) = 1 := by rw [map_mul, cb, ct0, one_mul]
    apply eq_of_pow (N := N) (ec.trans cf.symm) (by rw [ec]; exact one_ne_zero)
    calc
      (b * t)^N = (b ^ N * t ^ N) * (f ^ N * g) := by rw [mul_pow, hfg, mul_one]
      _ = f ^ N * (b ^ N * (1 + u)) := by unfold u; ring
      _ = f ^ N := by rw [hbu, mul_one]
  rw [← eq]
  apply hb.mul hv (ht.mono ?_)
  have := rebate (N := N) hv
  exact le_add_of_nonneg_right (by positivity)

/-! ## Prefix costs of small divisors -/

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)

include hζ

omit hv in
public lemma abs_primitive (v : AbsoluteValue ℂ ℝ) : v ζ = 1 := by
  apply pow_left_strictMonoOn₀ (NeZero.ne N) |>.injOn (v.nonneg _) zero_le_one
  dsimp only
  rw [← map_pow, hζ.pow_eq_one, map_one, one_pow]

private noncomputable def cost (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, -log (v (1 - ζ ^ (i+1)))

private lemma cost_mono : Monotone (cost v ζ) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold cost
  rw [Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  apply neg_nonneg.mpr
  apply Real.log_nonpos (v.nonneg _)
  rw [sub_eq_add_neg]
  exact (hv _ _).trans (by rw [map_one, v.map_neg, map_pow,
    abs_primitive hζ, one_pow, max_self])

omit hv [NeZero N] in
private lemma charge_pos {i : ℕ} (h : i + 1 < N) : 0 < v (1 - ζ ^ (i+1)) :=
  v.pos (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) h).symm)

private lemma cost_add (m n : ℕ) (h : m + n < N) :
    cost v ζ m + cost v ζ n ≤ cost v ζ (m+n) := by
  have e (a : ℕ) : cost v ζ (a+1) = cost v ζ a + -log (v (1 - ζ ^ (a+1))) :=
    Finset.sum_range_succ _ _
  induction m generalizing n with
  | zero => simp [cost]
  | succ m im =>
    induction n with
    | zero => simp [cost]
    | succ n ih =>
      have t : v (1 - ζ ^ ((m+1)+(n+1))) ≤
          max (v (1 - ζ ^ (m+1))) (v (1 - ζ ^ (n+1))) := by
        rw [pow_add, show 1 - ζ ^ (m+1)*ζ ^ (n+1) =
          (1 - ζ ^ (m+1)) + ζ ^ (m+1) * (1 - ζ ^ (n+1)) by ring]
        exact (hv _ _).trans (by rw [map_mul, map_pow, abs_primitive hζ, one_pow, one_mul])
      rcases le_max_iff.mp t with l|l
      · have hh : m+1+(n+1) = m+(n+1)+1 := by omega
        rw [hh] at l h ⊢
        rw [e m, e (m + (n+1)), add_right_comm]
        exact add_le_add (im (n+1) (by omega))
          (neg_le_neg (Real.log_le_log (charge_pos hζ h) l))
      · have hh : m+1+(n+1) = m+1+n+1 := by omega
        rw [hh] at l h ⊢
        rw [e n, e (m+1+n), ← add_assoc]
        exact add_le_add (ih (by omega))
          (neg_le_neg (Real.log_le_log (charge_pos hζ h) l))

omit hv in
private lemma cost_full : cost v ζ (N-1) = -log (v N) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  unfold cost
  rw [Nat.succ_sub_one, Finset.sum_neg_distrib, ← Real.log_prod, ← map_prod,
      hζ.prod_one_sub_pow_eq_order, Nat.cast_succ]
  intro i hi
  exact (charge_pos hζ (by rw [Finset.mem_range] at hi; omega)).ne'

private lemma cost_le (m : ℕ) (h : m < N) :
    cost v ζ m ≤ m * (2 * (-log (v N)) / N) := by
  have aux (i : ℕ) (hi : i * m < N) :
      i * cost v ζ m ≤ cost v ζ (i * m) := by
    induction i with
    | zero => simp [cost]
    | succ i ih =>
      rw [Nat.succ_mul] at hi ⊢
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left (ih (by omega)) _).trans (cost_add hv hζ _ _ hi)
  obtain rfl|hm := m.eq_zero_or_pos
  · simp [cost]
  let i := (N-1)/m
  have hi : i * m ≤ N-1 := Nat.div_mul_le_self ..
  have ipos : 0 < i := Nat.div_pos (by omega) hm
  have hb : i * cost v ζ m ≤ -log (v N) := by
    rw [← cost_full hζ]
    exact (aux i (by omega)).trans (cost_mono hv hζ hi)
  apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ) by positivity)
  apply hb.trans
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (le_div_iff₀ (by exact_mod_cast NeZero.pos N)).mpr
  calc
    _ ≤ (-log (v N)) * (m * (2 * i)) := by
      apply mul_le_mul_of_nonneg_left _ (rebate hv)
      have : N ≤ m * (i+1) := by
        have : N-1 < m * (i+1) := Nat.lt_mul_div_succ _ hm
        omega
      exact_mod_cast this.trans (Nat.mul_le_mul_left _ (by omega : i+1 ≤ 2*i))
    _ = _ := by ring

/-! ## Rotation control -/

private lemma rotation (cf : constantCoeff f = 1)
    (cg : constantCoeff g = 1) (E : rescale ζ f = g*f)
    (hg : Slope v s g) (h : ℕ) (hh : h < N) :
    v (coeff h f) ≤ exp (h * (s + 2 * (-log (v N)) / N)) := by
  suffices v (coeff h f) ≤ exp (h * s + cost v ζ h) by
    rw [mul_add]
    exact this.trans (Real.exp_le_exp.mpr (by gcongr; exact cost_le hv hζ h hh))
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, cf, cost]
    | succ h =>
      apply le_of_mul_le_mul_left _ (charge_pos (v := v) hζ hh)
      have e : (1 - ζ ^ (h+1)) * coeff (h+1) f = coeff (h+1) ((1-g)*f) := by
        rw [sub_mul 1 g, one_mul, map_sub, ← E, coeff_rescale]; ring
      have c : cost v ζ (h+1) = cost v ζ h + -log (v (1 - ζ ^ (h+1))) :=
        Finset.sum_range_succ _ _
      rw [← map_mul, e, c, ← add_assoc, Real.exp_add (_ + _),
          Real.exp_neg, Real.exp_log (charge_pos hζ hh),
          mul_left_comm, mul_inv_cancel₀ (charge_pos hζ hh).ne', mul_one, coeff_mul]
      apply sum_le hv
      rintro ⟨i,j⟩ hij
      change v (coeff i (1-g) * coeff j f) ≤ _
      have ij : i+j = h+1 := Finset.mem_antidiagonal.mp hij
      obtain rfl|hi := i.eq_zero_or_pos
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, cg, sub_self, zero_mul, map_zero]
        positivity
      rw [map_mul]
      apply (mul_le_mul ((slope_one.sub hv hg) i) (ih j (by omega) (by omega))
        (v.nonneg _) (Real.exp_pos _).le).trans
      rw [← Real.exp_add, ← add_assoc, ← add_mul, ← Nat.cast_add, ij, Real.exp_le_exp]
      exact add_le_add le_rfl (cost_mono hv hζ (by omega))

omit hv in
private lemma rescale_cyclicRadicalProduct (j : ZMod N → ℤ) :
    rescale ζ (cyclicRadicalProduct ζ j) = cyclicRadicalProduct ζ (cyclicDifference j) * cyclicRadicalProduct ζ j := by
  rw [← cyclicRadicalProduct_add, cyclicRadicalProduct,cyclicRadicalProduct, map_prod, ← Equiv.prod_comp (Equiv.addRight (1 : ZMod N))]
  refine Finset.prod_congr rfl fun b _ => ?_
  have modpow (k : ℕ) : ζ ^ (k % N) = ζ ^ k := by
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  have e : ζ ^ (-b).val = ζ ^ (-(b+1)).val * ζ := by
    conv => lhs; rw [show -b = -(b+1)+1 by abel]
    rw [ZMod.val_add, modpow, pow_add, ZMod.val_one_eq_one_mod, modpow, pow_one]
  rw [rescale_rescale, neg_mul, e, Pi.add_apply, cyclicDifference, sub_add_cancel]
  rfl

private lemma coeff_cyclicRadicalProduct_integral {j : ZMod N → ℤ}
    (hj : ∀ b, (j b : ZMod N) = 0) :
    Slope v 0 (cyclicRadicalProduct ζ j) := by
  rw [cyclicRadicalProduct]
  apply Finset.prod_induction _ _ (fun _ _ => Slope.mul hv) slope_one
  intro b _
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hj b)
  intro i
  rw [coeff_rescale, binomialSeries_coeff, Rat.smul_def, mul_one,
      mul_zero, Real.exp_zero,
      map_mul, map_pow, v.map_neg, map_pow, abs_primitive hζ, one_pow, one_pow, one_mul]
  have e : (j b:ℚ)/N = (a:ℚ)/↑(1:ℕ) := by
    rw [ha, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)]; simp
  rw [e]
  simpa using finite_choose (N := 1) hv a i

private lemma coeff_cyclicRadicalProduct_growth (j : ZMod N → ℤ) (d : ℕ)
    (hj : cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) :
    Slope v (4 * d * (-log (v N)) / N) (cyclicRadicalProduct ζ j) := by
  induction d generalizing j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    exact coeff_cyclicRadicalProduct_integral hv hζ (fun b => congrFun hj b)
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hj
    have step := ih (cyclicDifference j) (by
      rw [show (fun b => ((cyclicDifference j b : ℤ) : ZMod N)) =
          cyclicDifference (fun b => (j b : ZMod N)) from funext fun _ => Int.cast_sub ..]
      exact hj)
    rw [Nat.cast_succ, show 4 * ((d:ℝ)+1) * (-log (v N)) / N =
      (4*d*(-log (v N))/N + 2*(-log (v N))/N) + 2*(-log (v N))/N by ring]
    apply complete hv (g := cyclicRadicalProduct ζ (N • -j)) (constantCoeff_cyclicRadicalProduct ζ j)
    · exact rotation hv hζ (constantCoeff_cyclicRadicalProduct ..) (constantCoeff_cyclicRadicalProduct ..) (rescale_cyclicRadicalProduct hζ j) step
    · have hb := rebate (N := N) hv
      apply (coeff_cyclicRadicalProduct_integral hv hζ ?_).mono (by positivity)
      intro b
      simp
    · rw [← cyclicRadicalProduct_nsmul, ← cyclicRadicalProduct_add, ← smul_add, add_neg_cancel, smul_zero, cyclicRadicalProduct_zero]

/-- Finite-place cost of the product radical. Use `d` = degree bound plus one. -/
public lemma valuation_coeff_cyclicRadicalProduct_le (j : ZMod N → ℤ) (d : ℕ)
    (hj : cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) (h : ℕ) :
    v (coeff h (cyclicRadicalProduct ζ j)) ≤ exp (4 * d * h / N * (-log (v N))) := by
  convert coeff_cyclicRadicalProduct_growth hv hζ j d hj h using 2
  ring

end OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals
