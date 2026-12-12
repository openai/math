module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pump
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Coefficient estimates for block pumps

Entries of the matrices may be large or small, with a budget consisting
of an input cost minus an output cost per variable. The resulting
bounds respect charges. The extra overhead for collecting coefficients
depends only on the number of selected lanes and selected total degree,
not the number of samples.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open MvPolynomial
open Real (exp)
open scoped NNReal

variable {ι ℓ σ : Type*} [Fintype ι]
  (e : ι ↪ ℓ)

section Mass

variable [Fintype σ]

def selectedDegree (d : ℓ × σ →₀ ℕ) : ℕ :=
  ∑ i, blockDeg e d i

lemma selectedDegree_le [Fintype ℓ] (d : ℓ × σ →₀ ℕ) :
    selectedDegree e d ≤ d.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum_eq_block_add_off e]
  exact Nat.le_add_right ..

lemma SameGrade.selectedDegree_eq {e : ι ↪ ℓ} {a b : ℓ × σ →₀ ℕ}
    (h : SameGrade e a b) : selectedDegree e a = selectedDegree e b := by
  unfold selectedDegree
  rw [h.block]

lemma card_le_exp_of_sameGrade {s : Finset (ℓ × σ →₀ ℕ)} {d : ℓ × σ →₀ ℕ}
    (h : ∀ a ∈ s, SameGrade e a d) :
    (s.card : ℝ) ≤ exp (Fintype.card ι * (selectedDegree e d : ℝ)) := by
  classical
  let f (a : ↥s) (i : σ) (j : ι) : Fin (blockDeg e d i + 1) := ⟨a.val (e j, i), by
    rw [← (h _ a.property).block]
    exact Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun k => a.val (e k, i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext ⟨l, i⟩
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      exact congrArg Fin.val (congrFun (congrFun hab i) j)
    · rw [(h _ a.property).off l hl, (h _ b.property).off l hl]
  have hsize := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsize
  refine (Nat.cast_le (α := ℝ)).mpr hsize |>.trans ?_
  unfold selectedDegree
  rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum, Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  rw [Real.exp_nat_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

variable (w : σ → ℕ)

lemma selectedDegree_mul_le_blockMass {b : ℝ} (hw : ∀ i, b ≤ w i)
    (d : ℓ × σ →₀ ℕ) :
    b * (selectedDegree e d : ℝ) ≤ blockMass e w d := by
  rw [blockMass_eq_sum, selectedDegree, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg _)

lemma charge_mono {μ ν : ι → ℝ} (h : ∀ j, μ j ≤ ν j) (d : ℓ × σ →₀ ℕ) :
    charge e w μ d ≤ charge e w ν d :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (laneMass_nonneg ..)

lemma charge_const (c : ℝ) (d : ℓ × σ →₀ ℕ) :
    charge e w (fun _ => c) d = c * blockMass e w d := by
  rw [charge, blockMass, Finset.mul_sum]

lemma charge_ite [DecidableEq ι] (j : ι) (c : ℝ) (d : ℓ × σ →₀ ℕ) :
    charge e w (fun k => if k = j then c else 0) d = c * laneMass w d (e j) := by
  simp [charge, ite_mul]

lemma charge_neg (ν : ι → ℝ) (d : ℓ × σ →₀ ℕ) :
    charge e w (fun j => -ν j) d = -charge e w ν d := by simp [charge]

lemma charge_add (ν : ι → ℝ) (a b : ℓ × σ →₀ ℕ) :
    charge e w ν (a + b) = charge e w ν a + charge e w ν b := by
  simp [charge, laneMass_add, mul_add, Finset.sum_add_distrib]

lemma charge_single (ν : ι → ℝ) (i : σ) (j : ι) (n : ℕ) :
    charge e w ν (Finsupp.single (e j, i) n) = ν j * (w i * (n : ℝ)) := by
  classical
  rw [charge, Finset.sum_eq_single j]
  · simp [laneMass, Finsupp.single_apply]
  · intro k _ hkj
    simp [laneMass, hkj.symm]
  · simp

end Mass

section Algebra

variable {R : Type*} [CommRing R] (M : σ → Matrix ι ι R)

lemma pump_mem_coeffsSubring {s : Subring R}
    (hM : ∀ i j k, M i j k ∈ s)
    {f : MvPolynomial (ℓ × σ) R} (hf : f ∈ coeffsSubring _ s) :
    pump e M f ∈ coeffsSubring _ s := by
  have hp : pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [hp]
  refine bind₁_mem_coeffsSubring hf ?_
  rintro ⟨l, i⟩
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    rw [pump_X]
    exact sum_mem fun k _ =>
      mul_mem (C_mem_coeffsSubring.mpr (hM ..)) (X_mem_coeffsSubring _)
  · rw [pump_X_off _ _ hl]
    exact X_mem_coeffsSubring _

lemma charge_eq_of_pump_monomial [Fintype σ]
    (w : σ → ℕ) (ν : ι → ℝ) (hM : ∀ i j k, ν j ≠ ν k → M i j k = 0)
    {a d : ℓ × σ →₀ ℕ} {r : R} (h : coeff d (pump e M (monomial a r)) ≠ 0) :
    charge e w ν a = charge e w ν d := by
  obtain ⟨c, hc, he⟩ := mem_support_pump_rel e M
    (fun x y => charge e w ν x = charge e w ν y)
    (fun _ => rfl)
    (fun h1 h2 => by rw [charge_add, charge_add, h1, h2])
    (fun i j k h => by
      have hν : ν j = ν k := of_not_not fun hn => h (hM _ _ _ hn)
      rw [charge_single, charge_single, hν])
    (mem_support_iff.mpr h)
  exact eq_of_mem_support_monomial hc ▸ he

end Algebra

section Norm

variable {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ)
  (M : σ → Matrix ι ι R)

lemma l1_pump_le {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
    {v : F} (hone : v 1 = 1) {r s : ℓ × σ → ℝ≥0}
    (hM : ∀ i j, ∑ k, v (M i j k) * (s (e k, i) : ℝ) ≤ r (e j, i))
    (hoff : ∀ l, l ∉ Set.range e → ∀ i, s (l, i) ≤ r (l, i))
    (f : MvPolynomial (ℓ × σ) R) :
    l1 v s (pump e M f) ≤ l1 v r f := by
  have hp : pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [hp]
  refine l1_bind₁_le ?_ f
  rintro ⟨l, i⟩
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    rw [pump_X]
    exact (map_sum_le_sum ..).trans (by
      simpa [C_mul_X_eq_monomial, l1_monomial, radiusWeight_single] using hM i j)
  · rw [pump_X_off _ _ hl, l1_X, hone, one_mul]
    exact hoff l hl i

local instance : RingSeminormClass (AbsoluteValue R ℝ) R ℝ where
  map_zero := map_zero
  map_add_le_add := fun v => v.add_le
  map_neg_eq_map := fun v => v.map_neg
  map_mul_le_mul := fun v a b => (map_mul v a b).le

variable (w : σ → ℕ)

omit [Fintype ι] in
private def chargeRadius (C : ℝ) (ν : ι → ℝ) (x : ℓ × σ) : ℝ≥0 :=
  Function.extend e
    (fun j => ⟨exp (C - ν j * w x.2), (Real.exp_pos _).le⟩)
    (fun _ => 1) x.1

set_option backward.isDefEq.respectTransparency false in
omit [Fintype ι] in
private lemma chargeRadius_apply (C : ℝ) (ν : ι → ℝ) (j : ι) (i : σ) :
    (chargeRadius e w C ν (e j, i) : ℝ) = exp (C - ν j * w i) := by
  simp [chargeRadius, e.injective.extend_apply]
  rfl

omit [Fintype ι] in
private lemma chargeRadius_off (C : ℝ) (ν : ι → ℝ) {l : ℓ}
    (hl : l ∉ Set.range e) (i : σ) :
    chargeRadius e w C ν (l, i) = 1 :=
  Function.extend_apply' _ _ _ hl

variable [Fintype σ] [Fintype ℓ]

private lemma radiusWeight_chargeRadius (C : ℝ) (ν : ι → ℝ) (a : ℓ × σ →₀ ℕ) :
    radiusWeight (chargeRadius e w C ν) a =
      exp (C * selectedDegree e a - charge e w ν a) := by
  classical
  simp only [selectedDegree, blockDeg, charge, laneMass, Nat.cast_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Real.exp_sum,
    radiusWeight, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
  rw [Finset.prod_eq_one (s := (Finset.univ.map e)ᶜ), mul_one]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [chargeRadius_apply, ← Real.exp_nat_mul]
    congr 1
    ring
  · intro l hl
    have : l ∉ Set.range e := by simpa [Set.mem_range] using hl
    simp [chargeRadius_off _ _ _ _ this]

variable [Nontrivial R] {M} {R₀ : ℝ}

/--
Charge separation: ν denotes a cost subtracted at the source
and χ a cost added at the destination.
-/
lemma abv_coeff_pump_monomial (ν χ : ι → ℝ)
    (hM : ∀ i j k, v (M i j k) ≤ exp (R₀ + (χ k - ν j) * w i))
    (a d : ℓ × σ →₀ ℕ) :
    v (coeff d (pump e M (monomial a 1))) ≤
      exp ((R₀ + Fintype.card ι) * selectedDegree e a -
        charge e w ν a + charge e w χ d) := by
  let C : ℝ := R₀ + Fintype.card ι
  have hl := coeff_weight_le_l1 v (chargeRadius e w 0 χ) d (pump e M (monomial a 1))
  have hl' : l1 v (chargeRadius e w 0 χ) (pump e M (monomial a 1)) ≤
      l1 v (chargeRadius e w C ν) (monomial a 1) := by
    refine l1_pump_le e M (map_one v) ?_ ?_ _
    · intro i j
      simp only [chargeRadius_apply]
      calc
        _ ≤ ∑ _k : ι, exp (R₀ - ν j * w i) := by
          refine Finset.sum_le_sum fun k _ =>
            (mul_le_mul_of_nonneg_right (hM i j k) (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add]
          exact le_of_eq (congrArg exp (by ring))
        _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show C = (Fintype.card ι : ℝ) + R₀ from add_comm .., add_sub_assoc,
            Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))
            (Real.exp_pos _).le
    · intro l hl i
      simp [chargeRadius_off _ _ _ _ hl]
  rw [radiusWeight_chargeRadius, zero_mul, zero_sub, Real.exp_neg, ← div_eq_mul_inv] at hl
  rw [l1_monomial, map_one v, one_mul, radiusWeight_chargeRadius] at hl'
  rw [Real.exp_add]
  exact (div_le_iff₀ (Real.exp_pos _)).mp (hl.trans hl')

variable {d : ℓ × σ →₀ ℕ} {f : MvPolynomial (ℓ × σ) R} {B : ℝ}

omit [Nontrivial R] [Fintype ℓ] in
lemma abv_coeff_pump_of_term_le
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 →
      v (coeff a f * coeff d (pump e M (monomial a 1))) ≤ exp B) :
    v (coeff d (pump e M f)) ≤ exp (Fintype.card ι * (selectedDegree e d : ℝ) + B) := by
  classical
  let s := f.support.filter fun a => coeff d (pump e M (monomial a 1)) ≠ 0
  rw [coeff_pump, ← Finset.sum_subset (show s ⊆ f.support from Finset.filter_subset ..)]
  · have hgrade a (ha : a ∈ s) := sameGrade_of_pump_monomial (Finset.mem_filter.mp ha).2
    rw [Real.exp_add]
    refine (v.sum_le ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_exp_of_sameGrade e hgrade)
      (Real.exp_pos _).le)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha =>
      hf a (Finset.mem_filter.mp ha).1 (hgrade a ha) (Finset.mem_filter.mp ha).2
  · intro a ha h
    have : coeff d (pump e M (monomial a 1)) = 0 := by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨ha, hn⟩)
    rw [this, mul_zero]

lemma abv_coeff_pump_charge (ν χ : ι → ℝ)
    (hM : ∀ i j k, v (M i j k) ≤ exp (R₀ + (χ k - ν j) * w i))
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 →
      v (coeff a f) ≤ exp (B + charge e w ν a)) :
    v (coeff d (pump e M f)) ≤
      exp (B + charge e w χ d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d) := by
  have heq : B + charge e w χ d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d =
      Fintype.card ι * (selectedDegree e d : ℝ) +
      (B + charge e w χ d + (R₀ + Fintype.card ι) * selectedDegree e d) := by ring
  rw [heq]
  refine abv_coeff_pump_of_term_le _ _ ?_
  intro a ha hgr hne
  rw [map_mul]
  refine (mul_le_mul (hf a ha hgr hne) (abv_coeff_pump_monomial e v w ν χ hM a d)
    (v.nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, hgr.selectedDegree_eq]
  exact le_of_eq (congrArg exp (by ring))

lemma abv_coeff_pump {A : ℝ}
    (hM : ∀ i j k, v (M i j k) ≤ exp (R₀ + A * w i))
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 → v (coeff a f) ≤ exp B) :
    v (coeff d (pump e M f)) ≤
      exp (B + A * blockMass e w d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d) := by
  rw [← charge_const]
  refine abv_coeff_pump_charge e v w (fun _ => 0) _ ?_ ?_
  · simpa only [sub_zero] using hM
  · simpa only [charge_const, zero_mul, add_zero] using hf

lemma abv_coeff_pump_fixed
    (hM : ∀ i j k, v (M i j k) ≤ exp R₀)
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 → v (coeff a f) ≤ exp B) :
    v (coeff d (pump e M f)) ≤
      exp (B + (R₀ + 2 * Fintype.card ι) * selectedDegree e d) := by
  simpa using abv_coeff_pump (A := 0) (R₀ := R₀) e v (fun _ => 0) (by simpa using hM) hf

end Norm

section Damp

/-- Multivariate geometric series bound. -/
lemma _root_.Finsupp.sum_pow_degree_le [Fintype σ] {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r < 1) (s : Finset (σ →₀ ℕ)) :
    ∑ d ∈ s, r ^ d.degree ≤ ((1 - r)⁻¹)^Fintype.card σ := by
  classical
  let t (i : σ) := Finset.range (s.sup (fun d => d i) + 1)
  let emb : (σ →₀ ℕ) ↪ (σ → ℕ) := ⟨_, DFunLike.coe_injective⟩
  calc
    _ = ∑ x ∈ s.map emb, ∏ i, r ^ x i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, r ^ x i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      exact Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun d => d i) hd))
    _ ≤ _ := by
      rw [← Finset.prod_univ_sum t (fun _ n => r ^ n), ← Finset.card_univ,
        ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg h0 _) fun i _ => ?_
      rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr h1)]
      unfold t
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg h0 _)

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {R : Type*} [SeminormedCommRing R] {b : ℝ}

/-- ℓ¹ after damping each variable by a factor `exp (-b)`. -/
def damp (b : ℝ) : RingSeminorm (MvPolynomial σ R) :=
  l1 (SeminormedRing.toRingSeminorm R) (fun _ => ⟨exp (-b), (Real.exp_pos _).le⟩)

lemma damp_C (b : ℝ) (r : R) :
    damp b (C r : MvPolynomial σ R) = ‖r‖ :=
  l1_C ..

lemma damp_le_norm (hb : 0 ≤ b) (f : MvPolynomial σ R) :
    damp b f ≤ ‖f‖ := by
  rw [damp, norm_eq_l1]
  refine (l1_le_of_radiusWeight_le (A := 1) _ ?_).trans (mul_one _).le
  intro d _
  erw [radiusWeight_const]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))

set_option backward.isDefEq.respectTransparency false in
lemma norm_coeff_le_of_damp {f : MvPolynomial σ R} {A : ℝ}
    (h : damp b f ≤ exp A) (d : σ →₀ ℕ) :
    ‖coeff d f‖ ≤ exp (A + b * d.degree) := by
  unfold damp at h
  have he := (coeff_weight_le_l1 _ _ d f).trans h
  rw [radiusWeight_const] at he
  change ‖coeff d f‖ * exp (-b) ^ d.degree ≤ exp A at he
  rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at he
  rwa [Real.exp_add, mul_comm b, Real.exp_nat_mul]

set_option backward.isDefEq.respectTransparency false in
lemma damp_le_exp_card [Fintype σ] (hb : 1 ≤ b)
    {f : MvPolynomial σ R} (hf : ∀ d, ‖coeff d f‖ ≤ 1) :
    damp b f ≤ exp (Fintype.card σ) := by
  have htwo : (2 : ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hr : exp (-b) ≤ 2⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (htwo.trans (Real.exp_le_exp.mpr hb))
  erw [damp, l1_apply]
  simp only [radiusWeight_const]
  refine le_trans (b := ∑ d ∈ f.support, exp (-b) ^ d.degree) ?_ ?_
  · exact Finset.sum_le_sum fun d _ =>
      mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le _) (hf d)
  · refine (Finsupp.sum_pow_degree_le (Real.exp_pos _).le (by linarith) _).trans ?_
    have hpos : 0 < 1 - exp (-b) := by linarith
    have h : (1 - exp (-b))⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      linarith
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity)
      (h.trans htwo) (Fintype.card σ)

lemma damp_pump_le [NormOneClass R] {M : σ → Matrix ι ι R} (hb : 0 ≤ b)
    (hM : ∀ i j, ∑ k, ‖M i j k‖ ≤ exp b)
    (f : MvPolynomial (ℓ × σ) R) :
    damp b (pump e M f) ≤ ‖f‖ := by
  rw [damp, norm_eq_l1]
  refine l1_pump_le e M (by exact norm_one) ?_ ?_ _
  · intro i j
    rw [← Finset.sum_mul]
    change (∑ k, ‖M i j k‖) * exp (-b) ≤ 1
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (hM i j)
  · intro l _ i
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)

end Damp

lemma norm_coeff_pump_of_damp {K : Type*} [NormedField K] [Fintype ℓ] [Fintype σ]
    {M : σ → Matrix ι ι K} {R A b : ℝ} (w : σ → ℕ)
    (hM : ∀ i j k, ‖M i j k‖ ≤ exp (R + A * w i))
    {f : MvPolynomial (ℓ × σ) K} {B : ℝ} (hf : damp b f ≤ exp B)
    (d : ℓ × σ →₀ ℕ) :
    ‖coeff d (pump e M f)‖ ≤
      exp (B + b * d.degree + A * blockMass e w d +
        (R + 2 * Fintype.card ι) * selectedDegree e d) := by
  refine abv_coeff_pump e (NormedField.toAbsoluteValue K) w hM ?_
  intro a _ hgr _
  rw [← hgr.degree_eq]
  exact norm_coeff_le_of_damp hf a

end OAI.NumberTheory.Transcendence.CurvePeriods
