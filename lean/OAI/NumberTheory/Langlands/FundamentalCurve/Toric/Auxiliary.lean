module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Affine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Paid
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-!
# A binary auxiliary form

Paper 2 §18 (extraction). The auxiliary form for a finite set of
split primes. We keep the high half of the homogeneous coefficients
zero, so the congruence count is an ordinary univariate remainder count
(the point at infinity taking care of itself).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open AddMonoidAlgebra Polynomial

variable {q r h : ℕ}

def fieldPoly (q r : ℕ) : Polynomial ℤ := (X ^ q - X) ^ r

lemma phi_affine : affine (-phi q) = (X : Polynomial ℤ) ^ q - X := by
  simp [phi_eq, affine_single]

lemma phi_affine_pow : affine ((-phi q) ^ r) = fieldPoly q r := by
  rw [map_pow, phi_affine]; rfl


lemma fieldPoly_monic (hq : 1 < q) (r : ℕ) : (fieldPoly q r).Monic :=
  (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)).pow _

lemma fieldPoly_natDegree (hq : 1 < q) (r : ℕ) :
    (fieldPoly q r).natDegree = q * r := by
  rw [fieldPoly, natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow,
    Nat.mul_comm]
  simpa using hq

lemma pow_phi_neg_homog :
    Homog wt ((q + 1) * r) ((-phi (R := ℤ) q) ^ r) := by
  have h : Homog wt (q + 1) (-phi (R := ℤ) q) := by
    apply On.neg
    simpa using! phi_deg (R := ℤ) q 1
  simpa [mul_comm] using h.pow r

/-- The target condition (ideal power suffices). -/
def packetIdeal (q : ℕ) : Ideal ℤ[PairN] := irr (phi q, q)

lemma homogeneous_ideal {F : ℤ[PairN]} (hh : Homog wt h F) {I : Ideal ℤ[PairN]}
    (hc : ∀ j, cst ((affine F).coeff j) ∈ I) : F ∈ I := by
  rw [← hh.pack_affine, pack, writeW]
  exact I.sum_mem (fun _ _ => by rw [← cst_mul]; exact I.mul_mem_right _ (hc _))


lemma ideal_of_remainder {F : ℤ[PairN]} (hh : Homog wt h F)
    (hq : 1 < q) (hr : (q + 1) * r ≤ h) (hw : (affine F).natDegree + r ≤ h)
    (hc : ∀ j, (q : ℤ)^r ∣ (affine F %ₘ fieldPoly q r).coeff j) :
    F ∈ packetIdeal q ^ r := by
  obtain ⟨hp, hn⟩ : phi q ∈ packetIdeal q ∧ (q : ℤ[PairN]) ∈ packetIdeal q :=
    irr_le.mp le_rfl
  let G := pack (h - (q + 1) * r) (affine F /ₘ fieldPoly q r)
  have eg : affine G = affine F /ₘ fieldPoly q r :=
    affine_pack (by
      rw [natDegree_divByMonic _ (fieldPoly_monic hq _), fieldPoly_natDegree hq, add_mul]
      omega)
  let D := (-phi (R := ℤ) q)^r * G
  have hD : Homog wt h D := by
    have := (@pow_phi_neg_homog q r).mul
      (pack_homog (h - (q + 1) * r) (affine F /ₘ fieldPoly q r))
    rwa [Nat.add_sub_of_le hr] at this
  have rem : affine (F - D) = affine F %ₘ fieldPoly q r := by
    rw [map_sub, map_mul, phi_affine_pow, eg]
    exact sub_eq_iff_eq_add.mpr (modByMonic_add_div ..).symm
  rw [← sub_add_cancel F D]
  apply Ideal.add_mem
  · refine homogeneous_ideal (hh.sub hD) ?_
    intro j
    rw [rem]
    obtain ⟨x, hx⟩ := hc j
    rw [hx, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hn _)
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ((packetIdeal q).neg_mem hp) _)


def collisionKey (q r : ℕ) (f : Polynomial ℤ) (j : Fin (q * r)) : ZMod (q ^ r) :=
  (f %ₘ fieldPoly q r).coeff j

lemma collision {f g : Polynomial ℤ} (he : collisionKey q r f = collisionKey q r g)
    (hq : 1 < q) (j : ℕ) :
    (q : ℤ)^r ∣ ((f - g) %ₘ fieldPoly q r).coeff j := by
  by_cases hj : j < q * r
  · have hc := congrFun he ⟨j, hj⟩
    rw [sub_modByMonic, Polynomial.coeff_sub, ← Nat.cast_pow]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hc
  · have h := degree_modByMonic_lt (f - g) (fieldPoly_monic hq r)
    rw [degree_eq_natDegree (fieldPoly_monic hq r).ne_zero, fieldPoly_natDegree hq] at h
    rw [coeff_eq_zero_of_degree_lt (h.trans_le (by exact_mod_cast le_of_not_gt hj))]
    exact dvd_zero _


open Real

variable {ι : Type} [Fintype ι] (q : ι → Nat.Primes) (r : ι → ℕ)

lemma exists_collision {k : ℕ} (hk : k ≠ 0) (h : ℕ) (hh : h = 2 * k)
    (hQ : (∑ i, ((q i).val * r i : ℝ) * (r i * log (q i).val)) ≤ (h : ℝ)^2) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree < k ∧
      (∀ j, |(f.coeff j : ℝ)| ≤ exp (3 * h)) ∧
      ∀ i j, ((q i).val : ℤ) ^ r i ∣ (f %ₘ fieldPoly (q i).val (r i)).coeff j := by
  classical
  let N := ⌈exp (3 * h)⌉₊
  let inp (x : Fin k → Fin N) := affine (writeW (win k) fun i => ((x i).val : ℤ))
  let key x (i : ι) := collisionKey (q i).val (r i) (inp x)
  let (i : ι) : NeZero ((q i).val ^ r i) := ⟨pow_ne_zero _ (q i).property.ne_zero⟩
  obtain ⟨x, y, hxy, e⟩ := Fintype.exists_ne_map_eq_of_card_lt key (by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    have hq (i : ι) : 0 < ((q i).val : ℝ) := by exact_mod_cast (q i).property.pos
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _)
    rw [← log_lt_log_iff (Finset.prod_pos fun i _ => pow_pos (pow_pos (hq i) _) _)
      (pow_pos (exp_pos _) _), log_prod (fun i _ => (pow_pos (pow_pos (hq i) _) _).ne')]
    simp only [log_pow, log_exp, Nat.cast_mul]
    apply hQ.trans_lt
    rw [hh]
    push_cast
    have hk2 : (0 : ℝ) < (k : ℝ)^2 := by positivity
    nlinarith only [hk2])
  refine ⟨_, ?_, ?_, ?_, fun i => collision (congrFun e i) (q i).property.one_lt⟩
  · intro he
    apply hxy
    funext i
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff i.val) he
    apply Fin.ext
    simpa [inp, affine_write, sub_eq_zero] using hc
  · suffices (inp x - inp y).natDegree ≤ k - 1 by omega
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have : ¬ j < k := by omega
    simp [inp, affine_write, this]
  · intro j
    have bound (t : Fin N) : (t.val : ℝ) < exp (3 * h) := Nat.lt_ceil.mp t.isLt
    simp only [inp, Polynomial.coeff_sub, affine_write]
    split
    · rename_i hj
      push_cast
      exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ((bound _).le.trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))), sub_le_iff_le_add.mpr ((bound _).le.trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _)))⟩
    · simp; positivity

omit [Fintype ι] in
lemma pack_ne {f : Polynomial ℤ} (hf : f ≠ 0) (hh : f.natDegree ≤ h) :
    pack h f ≠ 0 := by
  intro he
  exact hf (by rw [← affine_pack hh, he, map_zero])

lemma aux_of_r {k : ℕ} (hk : k ≠ 0) (h : ℕ) (hh : h = 2 * k)
    (hQ : (∑ i, ((q i).val * r i : ℝ) * (r i * log (q i).val)) ≤ (h : ℝ)^2)
    (hr : ∀ i, ((q i).val + 1) * r i ≤ h) :
    ∃ f : Polynomial ℤ, pack h f ≠ 0 ∧
      (∀ j, |(f.coeff j : ℝ)| ≤ exp (3 * h)) ∧
      ∀ i, pack h f ∈ packetIdeal (q i).val ^ r i := by
  obtain ⟨f, hf, hd, hc, he⟩ := exists_collision q r hk h hh hQ
  have dh : f.natDegree ≤ h := by omega
  refine ⟨f, pack_ne hf dh, hc, fun i => ?_⟩
  apply ideal_of_remainder (pack_homog ..) (q i).property.one_lt (hr i)
  · rw [affine_pack dh]
    have : 2 * r i ≤ h := (Nat.mul_le_mul_right _ (by have := (q i).property.one_lt; omega)).trans (hr i)
    omega
  · rw [affine_pack dh]
    exact he i


/-- Auxiliary form for the prime-field obstruction. -/
structure Auxiliary (h : ℕ) (F : ℤ[PairN]) : Prop where
  pos : 0 < h
  homog : Homog wt h F
  ne : F ≠ 0
  size {K : Type} [Field K] [NumberField K] (v : Place K) :
    PolyBound v.abv (mapRingHom _ (Int.castRingHom K) F) (exp (archFee (4 * h) v))

lemma auxiliary_pack {f : Polynomial ℤ} (hh : 0 < h) (hf : pack h f ≠ 0)
    (hc : ∀ j, |(f.coeff j : ℝ)| ≤ exp (3 * h)) :
    Auxiliary h (pack h f) := by
  refine ⟨hh, pack_homog .., hf, ?_⟩
  intro K _ _ v
  simp only [pack, writeW, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    map_sum, mapRingHom_single, Int.coe_castRingHom]
  cases v with
  | finite v =>
    rw [archFee, exp_zero]
    refine PolyBound.sum_na v.isNonarchimedean zero_le_one ?_
    exact fun i _ => .single _ (v.isNonarchimedean.apply_intCast_le_one (by simp) (by simp) (by simp))
  | infinite v =>
    refine (PolyBound.sum (r := fun _ => exp (3 * h)) ?_).mono ?_
    · intro i hi
      apply PolyBound.single
      rw [Place.abv_infinite, v.map_intCast]
      exact hc i.val
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, archFee, show (4:ℝ)*h = h + 3*h by ring, exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le


theorem exists_auxiliary (T : ℕ) (hT : 2 ≤ T)
    (hs : (∑ i, log (q i).val / (q i).val) ≤ (T : ℝ)^2) :
    ∃ h F, Auxiliary h F ∧
      ∀ i, ∃ r, r * ((q i).val * T) = h ∧ F ∈ packetIdeal (q i).val ^ r := by
  let k := ∏ i, (q i).val * T
  let h := 2 * k
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (q i).property.ne_zero (by omega)
  have hd (i) : ∃ r, h = r * ((q i).val * T) := by
    have hk' : (q i).val * T ∣ k := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨r, hr⟩ := dvd_mul_of_dvd_right hk' 2
    exact ⟨r, hr.trans (mul_comm ..)⟩
  choose r hr using hd
  refine (aux_of_r q r hk h rfl ?_ ?_).elim (fun f ⟨hf, hc, he⟩ =>
    ⟨h, pack h f, auxiliary_pack (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hk))
      hf hc, fun i => ⟨r i, (hr i).symm, he i⟩⟩)
  · have tpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos tpos), Finset.mul_sum,
      mul_comm _ ((h : ℝ)^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).le
    rw [hr i]
    push_cast
    have pos : (0 : ℝ) < (q i).val := by exact_mod_cast (q i).property.pos
    field_simp
  · intro i
    rw [hr i, mul_comm (r i)]
    have := Nat.mul_le_mul_left (q i).val hT
    exact Nat.mul_le_mul_right _ (by have := (q i).property.pos; omega)


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
