module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Tariff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coeff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandShape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Winding budget on a coset

Combines scalar pricing on one label field with the coarse baseline
on a smaller field. The loss component needs to cover the difference
in root discriminant rates (up to an error).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price NumberField Real
open scoped Classical

variable {F K : GField} {C : Set K.G} {L : ℝ}

section

private lemma quotient_sum {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (q : G →* H) (hq : Function.Surjective q) (f : H → ℝ) :
    (∑ x, f (q x)) / Nat.card G = (∑ y, f y) / Nat.card H := by
  have hx y : (∑ x, f (q x)) = ∑ x, f (q x * y) := by
    obtain ⟨z,rfl⟩ := hq y
    simpa [map_mul] using (Equiv.sum_comp (Equiv.mulRight z) (fun x => f (q x))).symm
  have hy x : (∑ y, f (q x * y)) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.mulLeft (q x)) f
  rw [div_eq_div_iff (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne']
  calc
    _ = ∑ _y : H, ∑ x, f (q x) := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ = ∑ y, ∑ x, f (q x * y) := Finset.sum_congr rfl (fun y _ => hx y)
    _ = ∑ _x : G, ∑ y, f y := by rw [Finset.sum_comm]; simp_rw [hy]
    _ = _ := by simp [Nat.card_eq_fintype_card, mul_comm]

/-- Age box on a set of labels. -/
def cap (C : Set K.G) (a : ℝ) : K.G → ℝ := C.indicator fun _ => a

lemma cap_nonneg (C : Set K.G) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cap C a :=
  C.indicator_nonneg (fun _ _ => ha)

lemma cap_le (C : Set K.G) {a : ℝ} (ha : 0 ≤ a) (β : K.G) : cap C a β ≤ a := by
  by_cases h : β ∈ C <;> simp [cap,h,ha]

lemma coat_cap (I : FBand L) (C : Set K.G) (a : ℝ) :
    coat I (cap C a) = Profile.colored I.lo I.hi C a :=
  coat_indicator ..

lemma smul_cap (C : Set K.G) (a t : ℝ) : t • cap C a = cap C (t * a) := by
  funext β
  by_cases h : β ∈ C <;> simp [cap,h]

lemma Coset.cap_sum (hC : Coset F K C) (a : ℝ) :
    (∑ β, cap C a β) / Nat.card K.G = a / Nat.card F.G := by
  obtain ⟨h,β,rfl⟩ := hC
  simpa [cap, Set.indicator] using quotient_sum
    (GField.res h) (GField.surjective_res h) (fun γ => if γ = β then a else 0)

lemma Coset.cap_sq_sum (hC : Coset F K C) (a : ℝ) :
    (∑ β, cap C a β ^ 2) / Nat.card K.G = a^2 / Nat.card F.G := by
  rw [← hC.cap_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : β ∈ C <;> simp [cap,h]

end

lemma Coset.mass (hC : Coset F K C) (I : FBand L) {a : ℝ} (ha : 0 ≤ a) :
    (coat I (cap C a)).mass = I.len / Nat.card F.G * a := by
  rw [coat_mass]
  simp_rw [fun β => max_eq_left (show 0 ≤ cap C a β from cap_nonneg C ha β)]
  rw [div_mul_eq_mul_div, mul_div_assoc, hC.cap_sum]
  ring

lemma Coset.moment (hC : Coset F K C) (I : FBand L) {a : ℝ} (ha : 0 ≤ a) :
    (coat I (cap C a)).moment = I.moment / Nat.card F.G * a := by
  rw [coat_moment_of_nonneg I (cap_nonneg C ha),
    div_mul_eq_mul_div, mul_div_assoc, hC.cap_sum]
  ring

lemma log_lb {ℓ : ℝ} (hl : 0 < ℓ) (hl' : ℓ ≤ 1) : 1 / 2 ≤ log (2 / ℓ) := by
  refine le_trans ?_ (log_le_log (show 0 < 2 by norm_num)
    ((le_div_iff₀ hl).mpr (by linarith)))
  linarith [log_two_gt_d9]

private lemma arch_lower {β ℓ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 1) :
    -(200 * log (2/ℓ)) ≤ bandArch β ℓ := by
  unfold bandArch
  set z := ℓ / 2
  dsimp only
  have hz : 0 < z := by positivity
  have hz' : z ≤ 1 := by unfold z; linarith
  have hs := sinh_pos_iff.mpr hz
  have h1 : 0 ≤ (z + β * log (cosh z)) * (cosh z / sinh z) :=
    mul_nonneg (add_nonneg hz.le (mul_nonneg hβ (log_nonneg (one_le_cosh _))))
      (div_nonneg (cosh_pos z).le hs.le)
  have h2 : log (sinh z) ≤ z := (log_le_iff_le_exp hs).mpr (by
    rw [sinh_eq]; linarith [exp_pos z, exp_pos (-z)])
  linarith [log_le_sub_one_of_pos (show 0 < 4 * π by positivity), pi_lt_four,
    eulerMascheroniConstant_lt_two_thirds, log_lb hl hl',
    mul_le_of_le_one_left hz.le hβ']

lemma rate_error (K : GField) {ℓ : ℝ} (hl : 0 < ℓ) (hl' : ℓ ≤ 1) :
    |bandRate K ℓ - log (rootDiscr K) / 2| ≤ 100 * log (2/ℓ) := by
  rw [bandRate, abs_le]
  have := bandArch_upper (beta_nonneg K) (beta_le_one K) hl hl'
  have := arch_lower (beta_nonneg K) (beta_le_one K) hl hl'
  constructor <;> linarith

lemma moment_bound (I : FBand L) (hI : I.len ≤ 1) :
    I.moment ≤ 3 * I.lower * I.len := by
  have hex : exp I.len ≤ 3 := (exp_le_exp.mpr hI).trans (by linarith [exp_one_lt_d9])
  have he : exp I.len - 1 ≤ 3 * I.len := by
    have h := add_one_le_exp (-I.len)
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
    linarith [mul_le_mul_of_nonneg_right hex I.len_pos.le]
  rw [FBand.len, exp_sub, ← FBand.len, ← FBand.upper, ← FBand.lower] at he
  rw [sub_le_iff_le_add, div_le_iff₀ I.lower_pos] at he
  rw [FBand.moment]
  linarith

private lemma rate_margin (F K : GField) (I : FBand L) (hI : I.len ≤ 1)
    (a : ℝ) {d y : ℝ} (hd : 0 ≤ d) (hy : |log (rootDiscr K) - y| ≤ d) :
    |I.moment / Nat.card F.G * a^2 * (bandRate K I.len - y / 2)| ≤
      (300 + 3*d) * I.lower * a^2 * I.len * log (2/I.len) := by
  have hl := log_lb I.len_pos hI
  have hr : |bandRate K I.len - y / 2| ≤ (100 + d) * log (2 / I.len) := by
    have he := rate_error K I.len_pos hI
    have hd' := mul_le_mul_of_nonneg_left hl hd
    rw [abs_le] at *
    constructor <;> linarith only [he, hy, hd']
  have hm := div_nonneg I.moment_pos.le (Nat.cast_nonneg (α := ℝ) (Nat.card F.G))
  rw [abs_mul, abs_of_nonneg (mul_nonneg hm (sq_nonneg _))]
  calc
    _ ≤ 3 * I.lower * I.len * a^2 * ((100 + d) * log (2 / I.len)) := by
      apply mul_le_mul _ hr (abs_nonneg _) (by
        have := I.len_pos; have := I.lower_pos; positivity)
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (moment_bound I hI)) (sq_nonneg _)
      exact div_le_self I.moment_pos.le (by exact_mod_cast Nat.card_pos)
    _ = _ := by ring

/-- Loss tariff to supply the budget: loss matrix with zero diagonal,
at full cap covers a given log-root-different contribution. -/
structure LossTariff (F : GField) (I : FBand L) (C : Set K.G) (a y : ℝ)
    (loss : (K.G → ℝ) → ℝ) : Prop where
  matrix : MatrixCost loss (cap C a) 0
  single (β : K.G) : loss (swapIn 0 (cap C a) {β}) = 0
  le_full : I.moment / Nat.card F.G * a^2 * (y / 2) ≤ loss (cap C a)

variable {R : Arith} {X : R.Bundle} {P : Profile K.G → X.Cut} {w : ℝ}

lemma Tariff.singles_cap (h : Tariff X 1 w P)
    (I : FBand L) (hI : I.len ≤ log 2) (hC : Coset F K C)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass < w) :
    ∑ β, bill X P I (swapIn 0 (cap C a) {β}) =
      w * (coat I (cap C a)).moment + I.moment / Nat.card F.G * a^2 * bandRate K I.len := by
  rw [h.singles I hI (cap_nonneg C ha) hw, one_mul, one_mul]
  congr 1
  calc
    _ = I.moment * bandRate K I.len * ((∑ β, cap C a β ^ 2) / Nat.card K.G) := by ring
    _ = _ := by rw [hC.cap_sq_sum]; ring

lemma bill_baseline (P' : Profile F.G → X.Cut) (h : Tariff X 1 w P')
    (I : FBand L) (hI : I.len ≤ log 2) (hC : Coset F K C) (β : F.G)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass < w)
    (he : P (coat I (cap C a)) = P' (stamp I β a)) :
    bill X P I (cap C a) = w * (coat I (cap C a)).moment +
      I.moment / Nat.card F.G * a^2 * bandRate F I.len := by
  have hw' : (stamp I β a).mass < w := by
    rw [stamp_mass, max_eq_left ha, ← hC.mass I ha]
    exact hw
  rw [bill, he, h.single I hI β ha hw', hC.moment I ha]
  ring

lemma coset_budget (h : Tariff X 1 w P) (I : FBand L) (hI : I.len ≤ log 2)
    (hC : Coset F K C)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass < w)
    {d y : ℝ} (hd : |log (rootDiscr F)| ≤ d) (hy : |log (rootDiscr K) - y| ≤ d)
    (hbase : bill X P I (cap C a) = w * (coat I (cap C a)).moment +
      I.moment / Nat.card F.G * a^2 * bandRate F I.len)
    {loss : (K.G → ℝ) → ℝ} (hl : LossTariff F I C a y loss) :
    Budget (fun b => bill X P I b + loss b) (cap C a)
      (w * (coat I (cap C a)).moment) (bill X P I (cap C a)) (loss (cap C a))
      ((300 + 3*d) * I.lower * a^2 * I.len * log (2/I.len)) := by
  have hc := cap_nonneg C ha
  have hd' := (abs_nonneg _).trans hd
  have hI' : I.len ≤ 1 := hI.trans (by linarith [log_two_lt_d9])
  refine ((h.matrix I _ hw).add hl.matrix).budget hc ?_ rfl ?_ ?_
  · rw [coat_moment_of_nonneg I hc]
    ring
  · rw [Finset.sum_add_distrib, h.singles_cap I hI hC ha hw]
    simp only [hl.single, Finset.sum_const_zero]
    have he := (abs_le.mp (rate_margin F K I hI' a hd' hy)).2
    linarith only [hl.le_full, he]
  · rw [hbase, add_sub_cancel_left]
    simpa using rate_margin F F I hI' a hd' (y := 0) (by simpa)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
