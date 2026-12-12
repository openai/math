module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.IntegerBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Kummer
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.NumberTheory.Bertrand
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# An elementary Lehmer-type estimate

Over `ℚ(A)` with independent parameters, let `x` be nonzero
in a field extension of degree at most `H`. We'll see `x` must
have finite order under the following hypothesis.

There is a nonzero denominator `δ`, itself a radical over `ℚ(A)`.
Not only are `δ` and `δ * x` integral (over `ℤ[A]`), but through
a large range of powers they remain small (≤ 3/2) when tested by
automorphisms moving `A` into a box of radius comparable to `H`.

For these powers, we show that the trace of `x ^ j` (sum of the
powers of all conjugates of `x`) is an integer of size at most
`2 * H`, using `window`. By Frobenius the traces at `j` and `j * p`
for a suitable prime `p` are equal modulo `p` (here the denominator
needs care; again we use `window`). Since small, they are equal.
Interpolation then finishes the argument.

See `torsion`. We then bound the order by `order_bound`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open IntermediateField Finset

variable {s : Finset ℂ} {m H p n : ℕ}

/-- If the power sums agree on `s` and its image (with multiplicities),
through enough degrees, then the map lands in `s`. -/
private theorem permutes (f : ℂ → ℂ)
    (h : ∀ k ≤ 2 * s.card, ∑ v ∈ s, v ^ k = ∑ v ∈ s, f v ^ k) :
    ∀ v ∈ s, f v ∈ s := by
  classical
  have interp (t : Finset ℂ) (k : ℕ) (hk : k + t.card ≤ 2 * s.card) :
      ∑ v ∈ s, v ^ k * ∏ z ∈ t, (v - z) =
        ∑ v ∈ s, f v ^ k * ∏ z ∈ t, (f v - z) := by
    induction t using Finset.induction_on generalizing k with
    | empty => simpa using h k (by simpa using hk)
    | @insert z t hz ih =>
      rw [card_insert_of_notMem hz] at hk
      have eq (a b : ℂ) :
          a ^ k * ((a - z) * b) = a ^ (k + 1) * b - z * (a ^ k * b) := by ring
      simp only [prod_insert hz, eq, sum_sub_distrib, ← Finset.mul_sum]
      rw [ih (k + 1) (by omega), ih k (by omega)]
  have sub : s ⊆ s.image f := by
    intro v hv
    by_contra hnot
    let t := s.erase v ∪ s.image f
    have ht := interp t 0 (by
      rw [zero_add, two_mul]
      exact (card_union_le ..).trans (Nat.add_le_add (card_erase_le ..) card_image_le))
    simp only [pow_zero, one_mul] at ht
    have zero (w : ℂ) (hw : w ∈ t) : ∏ z ∈ t, (w - z) = 0 :=
      prod_eq_zero hw (sub_self _)
    rw [sum_eq_single_of_mem v hv (fun w hw hne =>
      zero _ (mem_union_left _ (mem_erase.mpr ⟨hne, hw⟩))),
      sum_eq_zero (fun w hw => zero _ (mem_union_right _ (mem_image_of_mem _ hw)))] at ht
    obtain ⟨z, hz, h⟩ := prod_eq_zero_iff.mp ht
    obtain rfl := sub_eq_zero.mp h
    exact (show v ∉ t by simp [t, hnot]) hz
  intro v hv
  exact (eq_of_subset_of_card_le sub card_image_le).symm ▸ mem_image_of_mem f hv

private theorem torsion_of_trace {x : ℂ} (hx : x ∈ s) (nz : x ≠ 0) (hp : 1 < p)
    (h : ∀ k ≤ 2 * s.card, ∑ v ∈ s, v ^ k = ∑ v ∈ s, v ^ (k * p)) :
    IsOfFinOrder x := by
  have powmem (k : ℕ) : x ^ (p ^ k) ∈ s := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ, pow_mul]
      refine permutes (· ^ p) (fun k hk => ?_) _ ih
      simp only [h k hk, pow_mul']
  obtain ⟨i, j, hij, heq⟩ := s.finite_toSet.exists_lt_map_eq_of_forall_mem powmem
  have lt := pow_right_strictMono₀ hp hij
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.sub_pos_of_lt lt, ?_⟩
  rw [pow_sub₀ _ nz lt.le, heq, mul_inv_cancel₀ (pow_ne_zero _ nz)]

/-- Frobenius calculation in a subring. -/
private theorem frob_sum (S : Subring ℂ) (hp : p.Prime)
    {f : ℂ → ℂ} (hf : ∀ v ∈ s, f v ∈ S) :
    ((∑ v ∈ s, f v) ^ p - ∑ v ∈ s, f v ^ p) / p ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | @insert v s hv ih =>
    have hs (w : ℂ) (hw : w ∈ s) := hf w (mem_insert_of_mem hw)
    let a : S := ⟨_, hf v (mem_insert_self ..)⟩
    let b : S := ⟨_, sum_mem hs⟩
    obtain ⟨r, hr⟩ := (Commute.all a b).exists_add_pow_prime_eq hp
    have := congrArg S.subtype hr
    simp only [map_add, map_mul, map_pow, map_natCast] at this
    rw [sum_insert hv, sum_insert hv]
    change (((a : ℂ) + b) ^ p - ((a : ℂ) ^ p + ∑ v ∈ s, f v ^ p)) / p ∈ S
    have hdiv (x y z t : ℂ) :
        (x + y + p * t - (x + z)) / p = (y - z) / p + t := by
      have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp; ring
    simp only [Subring.coe_subtype, mul_assoc] at this
    rw [this, hdiv]
    exact add_mem (ih hs) (mul_mem a.property (mul_mem b.property r.property))

private theorem fixed_difference (S : Subring ℂ) (hp : p.Prime) (k : ℕ)
    {d : ℂ} (hd : d ∈ S) (hf : ∀ v ∈ s, d * v ^ k ∈ S)
    {a b : ℤ} (ha : ∑ v ∈ s, v ^ k = a) (hb : ∑ v ∈ s, v ^ (k * p) = b) :
    d ^ p * (((a : ℂ) - b) / p) ∈ S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ a ^ p - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have e : ((a : ℂ) ^ p - a) / p = c := by
    rw [div_eq_iff (by exact_mod_cast hp.ne_zero), mul_comm]
    exact_mod_cast hc
  have h := frob_sum S hp hf
  simp only [mul_pow, ← pow_mul, ← Finset.mul_sum, ha, hb, ← mul_sub,
    mul_div_assoc] at h
  rw [show (a : ℂ) - b = (a ^ p - b) - (a ^ p - a) by ring, sub_div, mul_sub, e]
  exact sub_mem h (mul_mem (pow_mem hd _) (intCast_mem ..))

variable {A : Fin m → ℂ} {δ x : ℂ} {F : IntermediateField ℚ ℂ}

local notation "K" => adjoin ℚ (Set.range A)
local notation "R" => (8 * (H : ℝ))
local notation "L" => (32 * H ^ 2)

private theorem conjugates (le : K ≤ F) (rk : (K).relrank F ≤ H) (hx : x ∈ F) :
    ∃ s : Finset ℂ, s.card ≤ H ∧ ∀ v, v ∈ s ↔ ∃ σ : Gal(ℂ/K), σ x = v := by
  let S := Set.range fun σ : Gal(ℂ/K) => σ x
  have bd (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ S) : s.card ≤ H := by
    by_contra! h
    rw [← Fintype.card_coe] at h
    choose σ hσ using fun v : s => hs v.property
    obtain ⟨i, j, ne, eq⟩ := collision le rk h σ
    exact ne (Subtype.ext (by rw [← hσ, ← hσ]; exact eq x hx))
  have sf : S.Finite := by
    by_contra hi
    obtain ⟨s, hs, cs⟩ := Set.Infinite.exists_subset_card_eq hi (H + 1)
    exact (Nat.not_succ_le_self _) (cs ▸ bd s hs)
  exact ⟨sf.toFinset, bd _ (by simp), fun v => sf.mem_toFinset⟩

private theorem orbit_trace (hs : ∀ v, v ∈ s ↔ ∃ σ : Gal(ℂ/K), σ x = v) (j : ℕ) :
    ∑ v ∈ s, v ^ j ∈ K := by
  classical
  apply (Fields.fixed_iff_mem ..).mp
  intro σ
  have sub : s.image (σ : ℂ → ℂ) ⊆ s := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨τ, rfl⟩ := (hs w).mp hw
    exact (hs _).mpr ⟨τ.trans σ, rfl⟩
  conv_rhs =>
    rw [← eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ σ.injective]),
      sum_image σ.injective.injOn]
  simp

/-- An arithmetic rigidity consequence of `window`. -/
private theorem difference_eq (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    (hn : 0 < n) (ne : δ ≠ 0) (mem : δ ^ n ∈ K)
    (little : Stone A R δ (3 / 2))
    {a b : ℤ} (sa : |(a : ℝ)| ≤ 2 * H) (sb : |(b : ℝ)| ≤ 2 * H) (hp : 8 * H < p)
    (solid : δ * (((a : ℂ) - b) / p) ∈ solids A) :
    (a : ℂ) = b := by
  have h2 : 2 ≤ R := by
    have : 2 ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hp' : R < p := by exact_mod_cast hp
  have pp : 0 < (p : ℝ) := by linarith
  have small : Stone A R (δ * (((a : ℂ) - b) / p)) (3 / 4) := by
    refine ⟨solid, fun σ hs => ?_⟩
    rw [map_mul, norm_mul, map_div₀, map_sub, map_intCast, map_intCast, map_natCast,
      norm_div, Complex.norm_natCast]
    rw [show (3 : ℝ) / 4 = 3 / 2 * (1 / 2) by norm_num]
    refine mul_le_mul (little.test σ hs) ?_ (by positivity) (by norm_num)
    rw [div_le_iff₀ pp]
    apply (norm_sub_le ..).trans
    simpa using (add_le_add sa sb).trans (by linarith : _ ≤ 1 / 2 * (p : ℝ))
  obtain ⟨c, eq, bd⟩ := window hA h2 (by norm_num) (by linarith)
    ((K).div_mem (sub_mem (intCast_mem ..) (intCast_mem ..)) (_root_.natCast_mem ..))
    ne hn mem little small
  have c1 : |c| < 1 := by exact_mod_cast bd.trans_lt (by norm_num : (3 : ℝ) / 4 < 1)
  rw [abs_lt] at c1
  rw [div_eq_iff (by exact_mod_cast pp.ne'), show c = 0 by omega, Int.cast_zero,
    zero_mul] at eq
  exact sub_eq_zero.mp eq

/-- Lehmer-type estimate using tests in one large box. -/
public theorem torsion (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    (le : K ≤ F) (rk : (K).relrank F ≤ H) (hx : x ∈ F) (nz : x ≠ 0)
    (hn : 0 < n) (ne : δ ≠ 0) (mem : δ ^ n ∈ K)
    (little : ∀ j ≤ L, Stone A R (δ ^ j) (3 / 2))
    (small : ∀ j ≤ L, Stone A R ((δ * x) ^ j) (3 / 2)) :
    IsOfFinOrder x := by
  have pos : 0 < H := by omega
  have rh : 2 ≤ (H : ℝ) := by exact_mod_cast hH
  have mem' (j : ℕ) : (δ ^ j) ^ n ∈ K := by rw [pow_right_comm]; exact pow_mem mem j
  obtain ⟨s, cs, hs⟩ := conjugates le rk hx
  have conj (j : ℕ) (hj : j ≤ L) (v : ℂ) (hv : v ∈ s) :
      Stone A R (δ ^ j * v ^ j) (3 / 2) := by
    obtain ⟨τ, rfl⟩ := (hs v).mp hv
    apply stone_of_pow hn (by norm_num)
    have h := ((small j hj).pow n).move τ
    have fix : τ ((δ ^ j) ^ n) = (δ ^ j) ^ n := τ.commutes ⟨_, mem' j⟩
    rwa [mul_pow, mul_pow, map_mul, fix, map_pow, map_pow, ← mul_pow] at h
  have trace_int (j : ℕ) (hj : j ≤ L) :
      ∃ a : ℤ, ∑ v ∈ s, v ^ j = a ∧ |(a : ℝ)| ≤ 2 * H := by
    apply window hA (by linarith) (by positivity) (by linarith) (orbit_trace hs j)
      (pow_ne_zero _ ne) hn (mem' j) (little j hj)
    rw [Finset.mul_sum]
    refine (stone_sum s (conj j hj)).weaken ?_
    rw [sum_const, nsmul_eq_mul]
    have : (s.card : ℝ) ≤ H := by exact_mod_cast cs
    linarith
  obtain ⟨p, prime, hp, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * H) (by positivity)
  refine torsion_of_trace ((hs x).mpr ⟨1, rfl⟩) nz prime.one_lt fun k hk => ?_
  have hkp : k * p ≤ L := by
    apply (Nat.mul_le_mul (hk.trans (Nat.mul_le_mul_left _ cs)) hp').trans
    exact le_of_eq (by ring)
  have hk' : k ≤ L := (Nat.le_mul_of_pos_right k prime.pos).trans hkp
  obtain ⟨a, ha, sa⟩ := trace_int _ hk'
  obtain ⟨b, hb, sb⟩ := trace_int _ hkp
  rw [ha, hb]
  apply difference_eq hH hA hn (pow_ne_zero _ ne) (mem' _) (little _ hkp) sa sb hp
  rw [pow_mul]
  exact fixed_difference _ prime k (little _ hk').solid
    (fun v hv => (conj k hk' v hv).solid) ha hb

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

/-!
## Large-box bounds from small equations

We verify the hypotheses of `torsion` upon extracting a radical with
sufficiently small fractional exponents, by elementary polynomial estimates.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open MvPolynomial IntermediateField Real
open Arith Arith.Elim

variable {m H : ℕ} {A : Fin m → ℂ} {z : ℂ}

local notation "Poly" => MvPolynomial (Fin m) ℤ
local notation "K" => adjoin ℚ (Set.range A)
local notation "R" => (8 * (H : ℝ))
local notation "L" => (32 * H ^ 2)

-- Compare Arith.norm_aeval_le.
private theorem polynomial {P : Poly} (hp : IntMvSize H H P) :
    Stone A R (aeval A P) (exp ((m + 16 * H) * H + H)) where
  solid := solid_poly _
  test σ hs := by
    rw [arch_poly]
    have hc : 0 ≤ 16 * (H : ℝ) := by positivity
    have hx (i : Fin m) : ‖(σ ∘ A) i‖ ≤ exp (16 * H) :=
      (hs i).trans (by linarith [add_one_le_exp (16 * H)])
    have hi (a : ℤ) : ‖algebraMap ℤ ℂ a‖ ≤ ‖a‖ := by simpa using norm_zsmul_le a (1 : ℂ)
    refine (norm_eval₂Hom_le_pow hi (one_le_exp hc) hx P).trans ?_
    rw [add_mul, add_right_comm, exp_add]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [norm_eq_sum, exp_add]
      refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hp.coeff i)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using card_support_exp hp.deg) (exp_pos _).le
    · rw [← exp_nat_mul, mul_comm (16 * _), exp_le_exp]
      exact mul_le_mul_of_nonneg_right hp.deg hc

private def Paid (A : Fin m → ℂ) (H : ℕ) (z : ℂ) (b : ℕ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ d ∈ adjoin ℚ (Set.range A) ∧
    Stone A (8 * H) d (exp b) ∧ Stone A (8 * H) (d * z) (exp b)

private theorem paid_pow {b : ℕ} (h : Paid A H z b) (k : ℕ) :
    Paid A H (z ^ k) (k * b) := by
  obtain ⟨d, ne, mem, hd, hz⟩ := h
  refine ⟨d ^ k, pow_ne_zero _ ne, pow_mem mem _, ?_⟩
  rw [Nat.cast_mul, exp_nat_mul, ← mul_pow]
  exact ⟨hd.pow k, hz.pow k⟩

private theorem paid_prod {I : Type} [Fintype I] {z : I → ℂ} {b : I → ℕ}
    (h : ∀ i, Paid A H (z i) (b i)) : Paid A H (∏ i, z i) (∑ i, b i) := by
  unfold Paid at h
  choose d ne mem hd hz using h
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr fun i _ => ne i,
    prod_mem fun i _ => mem i, ?_⟩
  rw [Nat.cast_sum, exp_sum, ← Finset.prod_mul_distrib]
  exact ⟨stone_prod _ fun i _ => hd i, stone_prod _ fun i _ => hz i⟩

local notation "cost" => ((m + 18) * H ^ 2 : ℕ)
local notation "φ" => AlgHom.toRingHom (aeval A : Poly →ₐ[ℤ] ℂ)

private theorem paid_root (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    {P : Polynomial Poly} (ne : P ≠ 0) (coeffs : ∀ j, IntMvSize H H (P.coeff j))
    (hz : P.eval₂ φ z = 0) : Paid A H z cost := by
  let B := exp ((m + 16 * H) * H + H)
  have bpos : 0 < B := exp_pos _
  have save : 2 * B ≤ exp cost := by
    apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
      bpos.le).trans
    unfold B
    rw [← exp_add, exp_le_exp]
    have h : (2 : ℝ) ≤ H := by exact_mod_cast hH
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (show 0 ≤ (H : ℝ) ^ 2 - H by nlinarith)]
  let d := φ P.leadingCoeff
  have hd : d ≠ 0 := (map_ne_zero_iff _ (box_inj hA)).mpr
    (Polynomial.leadingCoeff_ne_zero.mpr ne)
  have ds : Stone A R d B := polynomial (coeffs P.natDegree)
  refine ⟨d, hd, aeval_mem _, ds.weaken (by linarith),
    (φ).isIntegralElem_leadingCoeff_mul P z hz, fun σ hs => ?_⟩
  let g := σ.toAlgHom.toRingHom
  let Q := (P.map φ).map g
  have lc : Q.leadingCoeff = σ d := by
    unfold Q
    rw [Polynomial.leadingCoeff_map_of_injective g.injective,
      Polynomial.leadingCoeff_map_of_injective (show Function.Injective φ from box_inj hA)]
    rfl
  have qn : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (lc.symm ▸ (map_ne_zero σ).mpr hd)
  have pos : 0 < ‖σ d‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hd)
  rw [map_mul, norm_mul]
  refine le_trans ((le_div_iff₀' pos).mp ?_) save
  rw [mul_div_assoc]
  have root : (P.map φ).IsRoot z := by rwa [Polynomial.IsRoot, Polynomial.eval_map]
  refine norm_root_le qn root.map fun i => ?_
  rw [lc, div_mul_cancel₀ _ pos.ne']
  unfold Q
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  exact (polynomial (coeffs i)).test σ hs

private theorem paid_zpow (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    (nz : z ≠ 0) (hz : PolynomialGap.SizedRoot A H z) (e : ℤ) :
    Paid A H (z ^ e) (e.natAbs * cost) := by
  obtain ⟨P, hd, hc, pn, ev⟩ := hz
  let Q := optionEquivLeft ℤ _ P
  have ne : Q ≠ 0 := by simpa [Q] using pn
  have coeffs (j) : IntMvSize H H (Q.coeff j) :=
    IntMvSize.optionCoeff ⟨by exact_mod_cast hd, hc⟩ _
  have root : Q.eval₂ φ z = 0 := by
    rw [← Polynomial.eval_map]
    unfold Q
    rwa [← atTuple_eq_map, eval_atTuple]
  cases e with
  | ofNat k => exact paid_pow (paid_root hH hA ne coeffs root) k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    refine paid_pow (paid_root hH hA (mt Polynomial.reverse_eq_zero.mp ne)
      (fun j => by rw [Polynomial.coeff_reverse]; exact coeffs _) ?_) (k + 1)
    let _ := invertibleOfNonzero nz
    rw [← invOf_eq_inv]
    exact (Polynomial.eval₂_reverse_eq_zero_iff φ z Q).mpr root

private theorem cheap {b n : ℕ} (hn : 0 < n)
    (hz : Stone A R (z ^ n) (exp b)) (hb : 3 * L * b ≤ n) (j : ℕ) (hj : j ≤ L) :
    Stone A R (z ^ j) (3 / 2) := by
  apply stone_of_pow hn (by norm_num)
  rw [pow_right_comm]
  apply (hz.pow j).weaken
  have loglb : (1 : ℝ) / 3 ≤ log (3 / 2) := by
    have := log_le_sub_one_of_pos (show 0 < (3 / 2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at this
    norm_num at this ⊢
    linarith
  have hj' : 3 * j * (b : ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 hj)).trans hb
  rw [← exp_nat_mul, ← le_log_iff_exp_le (by positivity), log_pow]
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left loglb (Nat.cast_nonneg n))

private theorem small_sum {I : Type} [Fintype I] {s C n : ℕ} (hH : 2 ≤ H)
    (hc : (s + 1) * 3 * 32 * (m + 18) ≤ 2 ^ C)
    (hs : Fintype.card I ≤ s) {e : I → ℤ}
    (he : ∀ i, (e i).natAbs * H ^ (C + 4) < n) :
    3 * L * ∑ i, (e i).natAbs * cost ≤ n := by
  have bd : (s + 1) * (3 * L) * cost ≤ H ^ (C + 4) := by
    rw [pow_add]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (H ^ 4)
      (hc.trans (Nat.pow_le_pow_left hH C)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
  rw [← mul_assoc, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : I, n := Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm _ (e i).natAbs]
      exact (Nat.mul_le_mul_left _ bd).trans (he i).le
    _ ≤ _ := by simpa using Nat.mul_le_mul_right n (Nat.le_succ_of_le hs)

public theorem Separation.of_estimates : Separation := by
  intro m s
  obtain ⟨C, hc⟩ := pow_unbounded_of_one_lt ((s + 1) * 3 * 32 * (m + 18))
    (by decide : 1 < 2)
  refine ⟨C + 4, fun H A F hH hA le rk I _ hs y ym yn ys =>
    ⟨by positivity, ym, yn, ?_⟩⟩
  intro x n hx hn e he hb
  have nz : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at he
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (yn i)) he.symm
  obtain ⟨d, ne, mem, hd, hd'⟩ :=
    paid_prod fun i => paid_zpow hH hA (yn i) (ys i) (e i)
  obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d hn
  rw [← he, ← mul_pow] at hd'
  have dn : δ ≠ 0 := fun h => ne (by rw [h, zero_pow hn.ne'])
  have low := small_sum hH hc.le hs hb
  have fin := torsion hH hA le rk hx nz hn dn mem (cheap hn hd low) (cheap hn hd' low)
  refine ⟨_, fin.orderOf_pos, (order_bound hA le rk hx fin).trans ?_, pow_orderOf_eq_one x⟩
  exact (Nat.mul_le_mul_right _ hH).trans
    ((pow_succ' H 2).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
