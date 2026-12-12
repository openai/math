module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Jets.RestrictedOperator
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pump
import OAI.NumberTheory.Transcendence.CurvePeriods.Core.PumpBound

/-!
# Local jet estimate

Here all absolute values are taken at the **tilted place**, which could
be archimedean or finite. The input polynomial has integer coefficients.
Pumping makes lane `k` a hyperplane degree: its variables (one per
sample) represent linear forms cutting out a product of hyperplanes.
We detect a substantial jet coefficient of low *weighted* degree in
this lane.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Jets
open MvPolynomial
open Real (exp)
open scoped Classical MvPolynomialNorm

variable {K n ℓ : Type} [NormedField K] [Fintype n] {m : ℕ}

local notation "Pol" => MvPolynomial (ℓ × Fin m) K
local notation "Deg" => (ℓ × Fin m →₀ ℕ)
local notation "Lat" => (Fin m → ℤ)
local notation "N" => (Fintype.card n : ℝ)

private lemma component (e : n ↪ ℓ) (β : Deg) (f : Pol) (hf : coeff β f ≠ 0)
    (M : Fin m → Matrix n n K) :
    ∃ p : Pol, p ≠ 0 ∧ (∀ d ∈ p.support, SameGrade e d β) ∧
      (∀ d, coeff d p = 0 ∨ coeff d p = coeff d f) ∧
      ∀ d, SameGrade e d β → coeff d (pump e M p) = coeff d (pump e M f) := by
  let p : Pol := ∑ d ∈ f.support.filter (fun d ↦ SameGrade e d β), monomial d (coeff d f)
  have hp (d) : coeff d p = if SameGrade e d β then coeff d f else 0 := by
    by_cases h : coeff d f = 0 <;> simp [p, coeff_sum, coeff_monomial, h]
  refine ⟨p, fun h ↦ hf ?_, fun d hd ↦ ?_, fun d ↦ ?_, fun d hd ↦ ?_⟩
  · simpa [SameGrade.refl, h] using (hp β).symm
  · by_contra h
    exact mem_support_iff.mp hd ((hp d).trans (ite_eq_right h))
  · rw [hp]; split <;> simp
  · rw [← sub_eq_zero, ← coeff_sub, ← map_sub]
    by_contra h
    obtain ⟨d', hd', hgr⟩ := mem_support_pump (mem_support_iff.mpr h)
    apply mem_support_iff.mp hd'
    exact (coeff_sub_apply d' p f).trans (sub_eq_zero.mpr ((hp d').trans (ite_eq_left (hgr.trans hd))))

namespace Slice

variable (S : Slice n ℓ)

private lemma exponent_le {M : Fin m → Matrix n n K} {k : n}
    {q : Lat → ℤ} {d : Deg} {c : K}
    (hn : S.op (fun i ↦ M i k) q (pump S.lane M (monomial d c)) ≠ 0)
    (i : Fin m) (hz : M i k S.z ≠ 0) {x : ℝ}
    (hdeg : Slab.Degree q (Pi.single i 1) x) :
    (d (S.lane k, i) : ℝ) ≤ x := by
  by_contra! hd
  apply hn
  apply S.op_kills (i := i) (ha := hz) (hd := hdeg _ hd)
  obtain ⟨b, hb⟩ := exists_add_of_le
    (Finsupp.single_le_iff.mpr (le_refl (d (S.lane k, i))))
  conv_rhs => rw [hb, add_comm, monomial_add_single]
  rw [map_mul, map_pow, pump_X, form]
  simp_rw [smul_eq_C_mul]
  exact dvd_mul_left ..

private lemma liftZ_le (a : n → K)
    (hm : ∀ j, ‖a j‖ ≤ ‖a S.z‖) (i : Fin m) :
    ‖S.liftZ i a‖ ≤ exp N := by
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase S.z, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_smul, norm_neg, norm_div]
      split <;> simpa using div_le_one_of_le₀ (hm j) (norm_nonneg _)
    _ ≤ N := by simp
    _ ≤ _ := by linarith only [Real.add_one_le_exp N]

variable [Fintype ℓ]

private lemma restrict_monomial_le (a : Fin m → n → K)
    (hm : ∀ i j, ‖a i j‖ ≤ ‖a i S.z‖) (d : Deg) (c : K) :
    ‖S.restrict a (monomial d c)‖ ≤ ‖c‖ * exp (N * selectedDegree S.lane d) := by
  rw [restrict_monomial]
  refine (norm_mul_le ..).trans ?_
  rw [norm_monomial]
  refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le ..).trans ?_) (norm_nonneg _)
  rw [selectedDegree, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [mul_comm, Real.exp_nat_mul]
  refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _)
    (S.liftZ_le _ (hm i) i) _).trans (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ?_))
  exact Finset.single_le_sum (f := fun j ↦ d (S.lane j, i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S.z)

private lemma op_pump_monomial_le {w : Fin m → ℕ} {M : Fin m → Matrix n n K}
    {A G : ℝ} (hM : ∀ i j k, ‖M i j k‖ ≤ exp (A * w i))
    (a : Fin m → n → K) (hm : ∀ i j, ‖a i j‖ ≤ ‖a i S.z‖)
    (d : Deg) (hG : blockMass S.lane w d = G)
    (hd : N * selectedDegree S.lane d ≤ G) (c : K)
    (q : Lat → ℤ)
    (hq : ∀ b, SameGrade S.lane b d → ‖q (S.last b)‖ ≤ exp G) :
    ‖S.op a q (pump S.lane M (monomial d c))‖ ≤ ‖c‖ * exp ((A + 4) * G) := by
  rw [show monomial d c = c • monomial d (1 : K) by rw [smul_eq_C_mul, C_mul_monomial, mul_one],
      map_smul, map_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let p := pump S.lane M (monomial d (1 : K))
  change ‖S.restrict a (S.diagFun q p)‖ ≤ _
  have grade b (hb : b ∈ p.support) : SameGrade S.lane b d :=
    (sameGrade_of_pump_monomial (mem_support_iff.mp hb)).symm
  have hcard := (card_le_exp_of_sameGrade _ grade).trans (Real.exp_le_exp.mpr hd)
  rw [show (A + 4) * G = G + ((G + A*G) + G + G) by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  rw [diagFun, map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine norm_sum_le_of_le _ fun b hb ↦ ?_
  refine (S.restrict_monomial_le a hm _ _).trans ?_
  have g := grade b hb
  rw [norm_mul, g.selectedDegree_eq, Real.exp_add _ G, Real.exp_add (G + A*G) G]
  gcongr
  · refine (abv_coeff_pump_monomial S.lane (NormedField.toAbsoluteValue K)
      (M := M) (R₀ := 0) w (fun _ ↦ 0) (fun _ ↦ A) ?_ d b).trans ?_
    · simp only [sub_zero, zero_add]
      exact hM
    rw [charge_const, charge_const, g.blockMass_eq, hG, zero_mul, sub_zero, zero_add]
    gcongr
  · exact (norm_intCast_le _).trans (hq b g)


private lemma extract {w : Fin m → ℕ} {M : Fin m → Matrix n n K}
    (hw : ∀ i, 0 < (w i : ℝ))
    {A G L δ : ℝ} (hM : ∀ i j k, ‖M i j k‖ ≤ exp (A * w i))
    (k : n) (hm : ∀ i j, ‖M i k j‖ ≤ ‖M i k S.z‖)
    (hz : ∀ i, M i k S.z ≠ 0)
    (β : Deg) (hG : blockMass S.lane w β = G)
    (hd : N * selectedDegree S.lane β ≤ G)
    (p : Pol) (hgr : ∀ d ∈ p.support, SameGrade S.lane d β)
    (q : Lat → ℤ) (hδ : 0 ≤ δ * G)
    (hdeg : ∀ i, Slab.Degree q (Pi.single i 1) (δ/(m+1)*G / w i))
    (hq : ∀ d, SameGrade S.lane d β → ‖q (S.last d)‖ ≤ exp G)
    (hl : exp (-L * G) ≤ ‖S.op (fun i ↦ M i k) q (pump S.lane M p)‖) :
    ∃ d, SameGrade S.lane d β ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(L+A+5)*G) ≤ ‖coeff d p‖ := by
  let a i := M i k
  let T d := S.op a q (pump S.lane M (monomial d (coeff d p)))
  have hs : exp (-L * G) ≤ ∑ d ∈ p.support, ‖T d‖ := by
    rw [p.as_sum, map_sum, map_sum] at hl
    exact hl.trans (norm_sum_le ..)
  have hs' : ∑ _d ∈ p.support, exp (-(L+1)*G) ≤ ∑ d ∈ p.support, ‖T d‖ := by
    refine le_trans ?_ hs
    rw [Finset.sum_const, nsmul_eq_mul, show -L*G = G + (-(L+1)*G) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr hd)) (by positivity)
  obtain ⟨d, hd', hdT⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero ((Real.exp_pos _).trans_le hs).ne') hs'
  have g := hgr d hd'
  refine ⟨d, g, ?_, ?_⟩
  · have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le hdT)
    calc
      _ ≤ ∑ _i : Fin m, δ/(m+1)*G :=
        Finset.sum_le_sum fun i _ ↦
          (le_div_iff₀' (hw i)).mp (S.exponent_le hn i (hz i) (hdeg i))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [hδ]
  · rw [← mul_le_mul_iff_left₀ (Real.exp_pos ((A + 4) * G)), ← Real.exp_add,
      show -(L+A+5)*G + (A+4)*G = -(L+1)*G by ring]
    exact hdT.trans (S.op_pump_monomial_le hM a hm _ ((g.blockMass_eq w).trans hG)
      (by rwa [g.selectedDegree_eq]) _ q (fun _ h ↦ hq _ (h.trans g)))

/-- Coherent jet detection at a tilted place. `M` is a right inverse
to the high-view matrix family `H`. Its `k`-th rows are normals to the
hyperplanes spanned (in this chart) by the sample vectors outside slot `k`.
-/
public theorem detect (hint : IntegerBound K) (n : Type) [Fintype n] [DecidableEq n]
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (A : ℝ)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (w : Fin m → ℕ),
      (∀ j, B ≤ w j) →
      (∀ j k, j < k → B * w j ≤ (w k : ℝ)) →
    ∀ {ℓ : Type} [Fintype ℓ] (S : Slice n ℓ) (k : n) (H M : Fin m → Matrix n n K),
      (∀ i, H i * M i = 1) →
      (∀ i j k, ‖M i j k‖ ≤ exp (A * w i)) →
      (∀ i j, ‖M i k j‖ ≤ ‖M i k S.z‖) →
      (∀ i, exp (-v * w i) ≤ ‖M i k S.y‖ / ‖M i k S.z‖ ∧
        ‖M i k S.y‖ / ‖M i k S.z‖ ≤ exp (-u * w i)) →
    ∀ (β : ℓ × Fin m →₀ ℕ) (G : ℝ),
      G = blockMass S.lane w β →
      B ≤ G →
      (∀ i, B * w i ≤ G) →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      coeff β f ≠ 0 →
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp (c * G)) →
    ∃ d, SameGrade S.lane β d ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(3+v+A+5) * G) ≤ ‖coeff d (pump S.lane H f)‖ := by
  obtain ⟨c, hc, hc1, B, hB, h⟩ := large_restriction hint m hu hv (δ := δ/(m+1))
    (by positivity)
  refine ⟨c, hc, hc1, max B (Fintype.card n / c), le_max_of_le_left hB, ?_⟩
  intro w hw hr ℓ _ S k H M hinv hM hm ht β G hG hg hgw f hβ hf
  have wb i := (le_max_left ..).trans (hw i)
  have wp i := zero_lt_one.trans_le (hB.trans (wb i))
  have gb := (le_max_left ..).trans hg
  have gp := zero_lt_one.trans_le (hB.trans gb)
  have dc : Fintype.card n * (selectedDegree S.lane β : ℝ) ≤ c * G := by
    rw [← div_le_iff₀' hc, ← div_mul_eq_mul_div, hG]
    exact selectedDegree_mul_le_blockMass _ _ (fun i ↦ (le_max_right ..).trans (hw i)) _
  have cl : c * G ≤ G := mul_le_of_le_one_left gp.le hc1
  obtain ⟨p, hp, hgr, hcoeff, hjet⟩ := component S.lane β f hβ H
  have lane d (hd : SameGrade S.lane d β) : laneMass w d (S.lane S.z) ≤ G := by
    rw [hG, ← hd.blockMass_eq]
    exact laneMass_le_blockMass ..
  have hb d : ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp (c * G) := by
    rcases hcoeff d with h' | h' <;> rw [h']
    · exact ⟨0, by simp, by simpa using (Real.exp_pos _).le⟩
    · exact hf d
  obtain ⟨q, hd, hq, t, hl⟩ := h (fun i ↦ w i) G wb
    (fun i j hij ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hr i j hij))
    (fun i ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hgw i)) gb
    S (fun i ↦ M i k) (fun i ↦ by simpa only [slope, norm_neg, norm_div] using ht i)
    p hp (fun d hd d' hd' ↦ congrFun ((hgr d hd).block.trans (hgr d' hd').symm.block))
    (fun d hd ↦ lane d (hgr d hd))
    ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr dc)) hb
  obtain ⟨d, g, hd', hc'⟩ := S.extract wp hM k hm (by
      intro i hi
      have := (Real.exp_pos _).trans_le (ht i).1
      simp [hi] at this) β hG.symm (dc.trans cl)
    (pump S.lane H p) (fun b hb ↦ by
      obtain ⟨a, ha, g⟩ := mem_support_pump hb
      exact g.symm.trans (hgr a ha)) q (mul_pos hδ gp).le hd
    (fun d g ↦ (hq d (lane d g)).trans (Real.exp_le_exp.mpr cl))
    (L := 3+v) (by
      rw [pump_pump, show H * M = 1 from funext hinv, pump_one]
      exact hl.trans (norm_coeff_le ..))
  exact ⟨d, g.symm, hd', (hjet d g) ▸ hc'⟩

end Slice

end OAI.NumberTheory.Transcendence.CurvePeriods.Jets
