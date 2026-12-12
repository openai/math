module

public import OAI.NumberTheory.Transcendence.Arith.Local.SenDLog
public import OAI.NumberTheory.Transcendence.Arith.Local.SenWeights

/-!
# Cost drop upon reducing a character

Given weights for a character `χ` mod `p^(k+1)`, build cheaper weights for
its mod-`p` reduction. First construct indexed polynomials `F a` by convolving
the weights with

`a ↦ (1+X)^⌊a/p⌋`.

They are equivariant, have constant term one and going from `a` to `a+p`
approximately multiplies by `1+X`. The dlog trick gives an equivariant scalar
`y a` with controlled norm and `y (a+p) - y a ≈ 1`. Thus
`z a := y (a+1) - y a` almost descends to normalized weights for the
mod-`p` reduction; we correct by averaging using the original weights.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Sen

open Polynomial IsUltrametricDist

variable {p k : ℕ} [Fact p.Prime] {G : OpenSubgroup (GQp p)}
  {χ : G → ZMod (p ^ (k+1))}
  {R B : ℝ}

local notation "A" => ZMod (p ^ (k+1))
local notation "K" => Qpbar p

private def kernelPoly (a : A) : K[X] :=
  (1 + X) ^ (a.val / p)

private theorem shift (a : A) :
    ((a + p : A).val / p = a.val / p + 1) ∨
      ((a + p : A).val / p = 0 ∧ a.val / p + 1 = p ^ k) := by
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  have e : (a + p : A).val / p = (a.val / p + 1) % p ^ k := by
    rw [show a + (p : A) = ↑(a.val + p) by simp, ZMod.val_natCast]
    generalize a.val = x
    rw [pow_succ, Nat.mod_mul_left_div_self, Nat.add_div_right _ hp]
  have h : a.val / p + 1 ≤ p ^ k := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_succ]; exact a.val_lt)
  rw [e]
  rcases h.lt_or_eq with h|h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · simp [h]

private theorem kernelPoly_shift (hR : 1 ≤ R) (a : A) :
    gauss hR (kernelPoly (a + p : A) - (1 + X) * kernelPoly a) ≤ wrap K hR p k := by
  rw [kernelPoly, kernelPoly, ← pow_succ']
  rcases shift a with h | ⟨h, e⟩
  · rw [h, sub_self, map_zero]
    exact (gauss hR).nonneg _
  · rw [h, e, pow_zero, AbsoluteValue.map_sub]
    exact le_rfl

private theorem make_y (hR : 1 ≤ R) (hc : Cost χ B) :
    ∃ y : A → K, (∀ a, ‖y a‖ ≤ R) ∧
      (∀ a, ‖y (a+p) - y a - 1‖ ≤ R * (B * wrap K hR p k)) ∧
      (∀ g : G, ∀ a, g.val (y a) = y (a + χ g)) := by
  obtain ⟨w, hsum, hb, he⟩ := hc
  let F (a : A) := ∑ b, C (w b) * kernelPoly (a-b)
  have coeff (a) : (F a).coeff 0 = 1 := by
    simp [F, kernelPoly, finsetSum_coeff, coeff_one_add_X_pow, hsum]
  have he' (g : G) (a : A) : (F a).map g.val.toRingHom = F (a + χ g) := by
    unfold F
    rw [Polynomial.map_sum]
    refine Fintype.sum_equiv (Equiv.addRight (χ g)) _ _ fun b => ?_
    simp [kernelPoly, he]
  obtain ⟨y, hy, ht, hy'⟩ := dlog_increment hR F fun a => by
    simpa [coeff] using coeff_gauss hR (F a) 0
  refine ⟨y, hy, fun a => (ht ..).trans ?_,
    fun g => hy' _ (Equiv.addRight (χ g)) (he' g)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold F
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply ((nonarch_gauss hR).apply_sum_le_sup Finset.univ_nonempty).trans
  refine Finset.sup'_le _ _ fun b _ => ?_
  rw [mul_left_comm (1+X), ← mul_sub, _root_.map_mul, gauss_C,
    add_sub_right_comm]
  exact mul_le_mul (hb b) (kernelPoly_shift hR _) ((gauss hR).nonneg _)
    ((norm_nonneg _).trans (hb b))


/-- Reduction of the character to its first layer. -/
@[expose] public def red (p k : ℕ) [Fact p.Prime] :
    ZMod (p ^ (k+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) _

private theorem approx_periodic {z : A → K} {E : ℝ}
    (hs : ∀ a : A, ‖z (a + p) - z a‖ ≤ E)
    {a b : A} (h : red p k a = red p k b) :
    ‖z a - z b‖ ≤ E := by
  have hdvd : p ∣ (a - b).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (red p k), ZMod.natCast_zmod_val,
      map_sub, h, sub_self]
  obtain ⟨n, hn⟩ := hdvd
  have ha : a = b + (p : A)*n := by
    rw [← Nat.cast_mul, ← hn, ZMod.natCast_zmod_val, add_sub_cancel]
  rw [ha]
  clear ha hn
  induction n with
  | zero => simpa using (norm_nonneg _).trans (hs b)
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, ← sub_add_sub_cancel _ (z (b + (p : A)*n))]
    exact (norm_add_le_max ..).trans (max_le (hs _) ih)


private theorem sum_short (y : A → K) :
    ∑ j : ZMod p, (y (j.val + 1) - y j.val) = y p - y 0 := by
  have h : ∑ j ∈ Finset.range p, (y (j + 1) - y j) = y p - y 0 := by
    simpa using Finset.sum_range_sub (fun j => y j) p
  rw [← h]
  exact Finset.sum_bij' (fun j _ => j.val) (fun n _ => n)
    (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j)) (fun _ _ => Finset.mem_univ _)
    (fun j _ => ZMod.natCast_zmod_val j) (fun n hn =>
      (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hn))) (fun _ _ => rfl)

/-- Cheap weights for the first layer. -/
public theorem Cost.red_cost (hc : Cost χ B) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hsmall : R * B^2 * wrap K hR p k < 1) :
    Cost (fun g => red p k (χ g)) R := by
  obtain ⟨y, hy, hs, he⟩ := make_y hR hc
  let z (a : A) := y (a+1) - y a
  let E := R * (B * wrap K hR p k)
  have hBE : B * E < 1 := by apply lt_of_eq_of_lt _ hsmall; dsimp [E]; ring
  have hice : E ≤ B * E :=
    le_mul_of_one_le_left ((norm_nonneg _).trans (hs 0)) hB
  have hz (a) : ‖z (a + p) - z a‖ ≤ E := by
    rw [show z (a + p) - z a = (y (a+1+p) - y (a+1) - 1) + -(y (a+p) - y a - 1) by
      unfold z; rw [add_right_comm a 1]; abel]
    exact (norm_add_le_max ..).trans (max_le (hs _) ((norm_neg _).trans_le (hs _)))
  have hez (g : G) a : g.val (z a) = z (a + χ g) := by
    unfold z
    rw [map_sub, he, he, add_right_comm]
  obtain ⟨w, hsum, hb, hew⟩ := hc
  let v (j : ZMod p) := ∑ a, w a * z (a + (j - red p k a).val)
  have hev (g : G) j : g.val (v j) = v (j + red p k (χ g)) := by
    unfold v
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.addRight (χ g)) _ _ fun a => ?_
    rw [Equiv.coe_addRight, map_mul, hew, hez, map_add, add_sub_add_right_eq_sub,
      add_right_comm]
  have hap (j : ZMod p) : ‖v j - z j.val‖ ≤ B * E := by
    unfold v
    rw [← one_mul (z (j.val : A)), ← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun a _ => ?_
    rw [← mul_sub, norm_mul]
    refine mul_le_mul (hb a) (approx_periodic hz ?_) (norm_nonneg _) (by positivity)
    simp
  let S := ∑ j, v j
  have happrox : ‖S - 1‖ < 1 := by
    apply lt_of_le_of_lt _ hBE
    rw [← sub_add_sub_cancel _ (∑ j : ZMod p, z j.val)]
    apply (norm_add_le_max ..).trans
    apply max_le
    · unfold S
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun j _ => hap j
    · unfold z
      rw [sum_short]
      apply le_trans _ hice
      simpa only [zero_add] using hs 0
  have hunit : ‖S‖ = 1 := by
    suffices ‖S‖ = ‖(-1 : K)‖ by simpa
    apply norm_eq_of_add_norm_lt_max
    rw [norm_neg, norm_one, ← sub_eq_add_neg]
    exact happrox.trans_le (le_max_right ..)
  have hne := norm_ne_zero_iff.mp (hunit ▸ one_ne_zero)
  have hes (g : G) : g.val S = S := by
    unfold S
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.addRight _) _ _ (hev g)
  refine ⟨fun j => v j * S⁻¹, ?_, fun j => ?_, fun g j => ?_⟩
  · rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hne
  · rw [norm_mul, norm_inv, hunit, inv_one, mul_one,
      ← sub_add_cancel (v j) (z j.val)]
    refine (norm_add_le_max ..).trans (max_le ((hap j).trans (hBE.le.trans hR)) ?_)
    unfold z
    rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le (hy _) ((norm_neg _).trans_le (hy _)))
  · simp only [map_mul, map_inv₀, hev, hes]

end OAI.NumberTheory.Transcendence.Arith.Local.Sen
