module

public import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# Rectangular packing comparison

For a linear form with coefficients `a i` in the global integers, estimate
the number of distinct high digit outputs up to a constant. Provided that
the precision is high enough and inputs have enough digits.

Used for the sharp remainder counts of Paper 7.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open ArithmeticGeometry.Langlands

open NumberField Module

open scoped ComplexConjugate

private lemma pack {X Y I : Type} [Finite Y] [Fintype I] (f : X → Y)
    (g : X → I → ℂ) (star : I → I) (star_g : ∀ x i, g x (star i) = conj (g x i))
    {R : I → ℝ} (hR : ∀ i, 1 ≤ R i) {C s ε : ℝ} (hC : 0 < C) (hs : 0 < s) (he : 0 < ε)
    (bound : ∀ x i, ‖g x i‖ ≤ C * R i * s)
    (sep : ∀ x y, f x = f y → (∀ i, ‖g x i - g y i‖ ≤ 2 * (ε * s)) → x = y) :
    (Nat.card X : ℝ) ≤ Nat.card Y * ((4 * C / ε + 1) ^ Fintype.card I * ∏ i, R i) := by
  let z (x : X) (i) := (g x i).re + (g x i).im
  let u (x : X) (i) := (z x i + 2 * (C * R i * s)) / (ε * s)
  have sz x i : |z x i| ≤ 2 * (C * R i * s) := by
    rw [two_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((Complex.abs_re_le_norm _).trans (bound x i))
      ((Complex.abs_im_le_norm _).trans (bound x i)))
  have pos x i : 0 ≤ u x i := div_nonneg (by linarith [(abs_le.mp (sz x i)).1]) (by positivity)
  have bd x i : u x i ≤ 4 * C / ε * R i := by
    rw [show 4 * C / ε * R i = 4 * (C * R i * s) / (ε * s) by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (sz x i)).2]
  have near x y i (h : ⌊u x i⌋₊ = ⌊u y i⌋₊) : z x i - z y i ≤ ε * s := by
    rw [← div_le_one (by positivity)]
    have e : (z x i - z y i) / (ε * s) = u x i - u y i := by
      unfold u
      rw [← sub_div, add_sub_add_right_eq_sub]
    have hu := Nat.lt_floor_add_one (u x i)
    rw [h] at hu
    rw [e]
    linarith [Nat.floor_le (pos y i)]
  let encode (x : X) : Y × (∀ i, Fin (⌊4 * C / ε * R i⌋₊ + 1)) :=
    (f x, fun i => ⟨⌊u x i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (bd x i))⟩)
  have inj : Function.Injective encode := by
    intro x y h
    refine sep x y (congrArg Prod.fst h) fun i => ?_
    have hh (j) : ⌊u x j⌋₊ = ⌊u y j⌋₊ := congrArg (fun a => (a.2 j).val) h
    have a := near x y i (hh i)
    have b := near y x i (hh i).symm
    have c := near x y (star i) (hh _)
    have d := near y x (star i) (hh _).symm
    unfold z at a b c d
    simp only [star_g, Complex.conj_re, Complex.conj_im] at c d
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, two_mul]
    exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  refine (Nat.cast_le (α := ℝ) |>.mpr (Nat.card_le_card_of_injective encode inj)).trans ?_
  rw [Nat.card_prod, Nat.card_pi, Nat.cast_mul, Nat.cast_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (by intros; positivity) fun i _ => ?_
  rw [Nat.card_fin, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hi := hR i
  exact add_le_add (Nat.floor_le (by positivity)) hi

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K}

variable (c) in
/-- Arbitrary short sections at the place fixed by a codec (the codec is
only used to fix the place and base). We do not require that zero is
represented by zero. -/
structure Digits where
  rep : ∀ {n}, Word K n → 𝓞 E
  sectionRep {n} (x : Word K n) : c.red n (rep x) = x
  C : ℝ
  pos : 0 < C
  short {n} (x : Word K n) (σ : E →+* ℂ) : ‖σ (rep x)‖ ≤ C * c.base ^ n

def codecDigits (c : Codec E K) : Digits c :=
  ⟨c.τ, c.red_τ, c.C, c.C_pos, c.norm_τ_le⟩

variable {I : Type} [Fintype I] [Nonempty I]

/-- A linear-form digit test. -/
structure Box {c : Codec E K} (r : Digits c) (I : Type) where
  b : ℕ
  d : ℕ
  a : I → 𝓞 E

namespace Box

variable {r : Digits c} (x : Box r I)
local notation "Γ" => E →+* ℂ

def atEmb (σ : Γ) := σ.comp (algebraMap (𝓞 E) E)

def maximum (σ : Γ) := Finset.univ.sup' Finset.univ_nonempty
  (fun i => ‖atEmb σ (x.a i)‖)

/-- The expansion factor at an infinite embedding. -/
def gain (σ : Γ) : ℝ := max 1 (x.maximum σ * c.base ^ x.b / c.base ^ x.d)

lemma gain_one (σ) : 1 ≤ x.gain σ := le_max_left ..

lemma gain_pos (σ) : 0 < x.gain σ := zero_lt_one.trans_le (x.gain_one _)

lemma maximum_le (σ) (i) : ‖atEmb σ (x.a i)‖ ≤ x.maximum σ :=
  Finset.le_sup' (fun i => ‖atEmb σ (x.a i)‖) (Finset.mem_univ i)

lemma maximum_mul (σ) :
    x.maximum σ * c.base ^ x.b ≤ x.gain σ * c.base ^ x.d :=
  (div_le_iff₀ (pow_pos c.base_pos x.d)).mp (le_max_right ..)

lemma maximum_pos {σ} (h : 1 < x.gain σ) : 0 < x.maximum σ := by
  have hb := c.base_pos
  by_contra! ha
  exact h.not_ge (max_le le_rfl ((div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)) (by positivity)).trans zero_le_one))

lemma maximum_eq {σ} (h : 1 < x.gain σ) :
    x.maximum σ * c.base ^ x.b = x.gain σ * c.base ^ x.d := by
  apply (div_eq_iff (pow_pos c.base_pos x.d).ne').mp
  rw [gain] at h ⊢
  rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le]

lemma maximum_conj (σ) : x.maximum ((starRingEnd ℂ).comp σ) = x.maximum σ := by
  simp [maximum, atEmb]

lemma gain_conj (σ) : x.gain ((starRingEnd ℂ).comp σ) = x.gain σ := by
  simp [gain, maximum_conj]

abbrev input := I → Word K x.b

def form (w : x.input) : 𝓞 E :=
  ∑ i, x.a i * r.rep (w i)

def lo (w : x.input) : 𝓞 E :=
  r.rep (c.red x.d (x.form w))

def hi (w : x.input) : 𝓞 E :=
  x.form w - x.lo w

def run (n : ℕ) (w : x.input) : Word K n :=
  c.red n (x.hi w)

def count (n : ℕ) := (Set.range (x.run n)).ncard

omit [Nonempty I] in
lemma lo_small (σ) (w) : ‖atEmb σ (x.lo w)‖ ≤ r.C * c.base ^ x.d := r.short _ σ

omit [Nonempty I] in
lemma red_hi (w) : c.red x.d (x.hi w) = 0 := by
  rw [hi, map_sub, lo, r.sectionRep, sub_self]

lemma form_small (σ) (w) :
    ‖atEmb σ (x.form w)‖ ≤ Fintype.card I * (r.C * (x.gain σ * c.base ^ x.d)) := by
  have hb := c.base_pos
  have hr := r.pos
  rw [form, map_sum]
  conv_rhs => rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, norm_mul]
  calc
    _ ≤ x.maximum σ * (r.C * c.base ^ x.b) :=
      mul_le_mul (x.maximum_le σ i) (r.short _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (x.maximum_le σ i))
    _ = r.C * (x.maximum σ * c.base ^ x.b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (x.maximum_mul _) hr.le

lemma hi_small (σ) (w) :
    ‖atEmb σ (x.hi w)‖ ≤ ((Fintype.card I : ℝ) + 1) * r.C * x.gain σ * c.base ^ x.d := by
  have hb := c.base_pos
  have hr := r.pos
  rw [hi, map_sub]
  refine (norm_sub_le ..).trans ((add_le_add (x.form_small σ w) (x.lo_small σ w)).trans ?_)
  conv_rhs => rw [mul_assoc, mul_assoc, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) (x.gain_one σ)) hr.le)

private lemma unique {u v : 𝓞 E} {n} (red : c.red n u = c.red n v)
    (near : ∀ σ : Γ, ‖atEmb σ u - atEmb σ v‖ < c.base ^ n) :
    u = v := by
  by_contra h
  refine (c.spacing (by rw [map_sub, red, sub_self]) (sub_ne_zero.mpr h)).not_gt ?_
  rw [house, pi_norm_lt_iff (pow_pos c.base_pos n)]
  intro σ
  change ‖atEmb σ (u - v)‖ < _
  rw [map_sub]
  exact near σ

lemma upper_aux (n : ℕ) :
    (x.count n : ℝ) ≤
      (4 * (((Fintype.card I : ℝ) + 1) * r.C) / (1/4) + 1) ^ Fintype.card (Γ) *
        ∏ σ, x.gain σ := by
  have hr := r.pos
  have sub : Set.range (x.run n) ⊆ c.red n '' Set.range x.hi := by
    rintro _ ⟨w, rfl⟩
    exact ⟨x.hi w, ⟨_, rfl⟩, rfl⟩
  have le := (Set.ncard_le_ncard sub ((Set.finite_range _).image _)).trans
    (Set.ncard_image_le (Set.finite_range _))
  rw [count]
  refine ((Nat.cast_le (α := ℝ)).mpr le).trans ?_
  rw [← one_mul (_ * ∏ σ, _)]
  have eq : (1 : ℝ) = Nat.card Unit := by simp
  nth_rw 1 [eq]
  refine pack (fun _ : Set.range x.hi => ()) (fun z σ => atEmb σ z.val)
    ((starRingEnd ℂ).comp ·) (fun _ _ => rfl)
    x.gain_one (by positivity) (pow_pos c.base_pos x.d) (by norm_num) ?_ ?_
  · rintro ⟨_, w, rfl⟩ σ
    exact x.hi_small σ w
  · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ _ h
    exact Subtype.ext (unique (c := c) (n := x.d)
      ((x.red_hi u).trans (x.red_hi v).symm) (fun σ =>
        (h σ).trans_lt (by linarith [pow_pos c.base_pos x.d])))

def Enough (n : ℕ) : Prop :=
  (∀ σ, x.gain σ ≤ c.base ^ x.b) ∧
  (∀ σ, 2 * (((Fintype.card I : ℝ) + 1) * r.C * x.gain σ * c.base ^ x.d) < c.base ^ n)

lemma unwrap {n} (hf : x.Enough n) {u v} (h : x.run n u = x.run n v) :
    x.hi u = x.hi v := by
  refine unique (c := c) h fun σ => ?_
  refine (norm_sub_le ..).trans_lt ((add_le_add (x.hi_small σ u) (x.hi_small σ v)).trans_lt ?_)
  rw [← two_mul]
  exact hf.2 σ

/-! For the lower bound encode inputs by
* run output
* auxiliary coordinates on inputs, sheared at one maximal coefficient
  per embedding. There we send the corresponding coordinate of the
  low output instead, so the available range shrinks by exactly the
  desired gain.
-/

section Lower
open scoped Classical

private def pivot (σ : Γ) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖atEmb σ (x.a i)‖)).choose

private lemma pivot_conj (σ) : x.pivot ((starRingEnd ℂ).comp σ) = x.pivot σ := by
  let pick (f : I → ℝ) := (Finset.exists_mem_eq_sup' Finset.univ_nonempty f).choose
  apply congrArg pick
  funext i
  exact Complex.norm_conj _

private lemma pivot_norm (σ) : ‖atEmb σ (x.a (x.pivot σ))‖ = x.maximum σ :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => ‖atEmb σ (x.a i)‖)).choose_spec.2.symm

private def shear (u : x.input) (σ) (i) :=
  if i = x.pivot σ ∧ 1 < x.gain σ then
    atEmb σ (x.lo u) / atEmb σ (x.a i)
  else atEmb σ (r.rep (u i))

private def width (σ) (i) :=
  c.base ^ x.b / (if i = x.pivot σ then x.gain σ else 1)

private lemma width_one {n} (hf : x.Enough n) (σ i) : 1 ≤ x.width σ i := by
  rw [width]
  split
  · exact (one_le_div (x.gain_pos _)).mpr (hf.1 σ)
  · rw [div_one]; exact one_le_pow₀ c.one_lt_base.le

private lemma width_prod :
    (∏ p : (Γ) × I, x.width p.1 p.2) =
      (Nat.card x.input : ℝ) / ∏ σ, x.gain σ := by
  rw [Fintype.prod_prod_type, input, Nat.card_fun, Nat.cast_pow, c.card]
  simp only [width, Finset.prod_div_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true, Finset.prod_const, Finset.card_univ]
  rw [Embeddings.card, pow_right_comm _ (Fintype.card I), Nat.card_eq_fintype_card]

private lemma shear_conj (u σ i) :
    x.shear u ((starRingEnd ℂ).comp σ) i = conj (x.shear u σ i) := by
  rw [shear, shear, pivot_conj, gain_conj]
  split
  · rw [map_div₀]; rfl
  · rfl

private lemma shear_le (u σ i) : ‖x.shear u σ i‖ ≤ r.C * x.width σ i := by
  rw [shear, width]
  by_cases h : i = x.pivot σ ∧ 1 < x.gain σ
  · rw [ite_eq_left h, h.1, ite_eq_left rfl, norm_div, pivot_norm]
    rw [← mul_div_assoc, div_le_div_iff₀ (x.maximum_pos h.2) (x.gain_pos _)]
    refine (mul_le_mul_of_nonneg_right (x.lo_small σ u) (x.gain_pos _).le).trans ?_
    rw [mul_right_comm, mul_assoc, ← x.maximum_eq h.2, ← mul_assoc, mul_right_comm]
  · have : (if i = x.pivot σ then x.gain σ else 1) = 1 := by
      split
      · rename_i e
        exact le_antisymm (not_lt.mp (fun g => h ⟨e, g⟩)) (x.gain_one _)
      · rfl
    rw [ite_eq_right h, this, div_one]
    exact r.short _ _

/-- Reconstruction at the pivot using exact hi. -/
private lemma reconstruct {σ} (hg : 1 < x.gain σ) (u) :
    let p := x.pivot σ
    let f := atEmb σ
    f (x.a p) * f (r.rep (u p)) =
      f (x.hi u) + f (x.a p) * x.shear u σ p -
        ∑ i ∈ Finset.univ.erase p, f (x.a i) * x.shear u σ i := by
  intro p f
  have hn : f (x.a p) ≠ 0 := by
    rw [← norm_pos_iff, show ‖f (x.a p)‖ = x.maximum σ from x.pivot_norm σ]
    exact x.maximum_pos hg
  rw [shear, ite_eq_left ⟨rfl, hg⟩, hi, map_sub, mul_div_cancel₀ _ hn, sub_add_cancel]
  rw [eq_sub_iff_add_eq, form, map_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p), map_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [shear, ite_eq_right (fun h => (Finset.mem_erase.mp hi).1 h.1), map_mul]

private lemma recover {u v} (h : x.hi u = x.hi v) {σ} {t : ℝ} (ht : 0 ≤ t)
    (near : ∀ i, ‖x.shear u σ i - x.shear v σ i‖ ≤ t) (i) :
    ‖atEmb σ (r.rep (u i)) - atEmb σ (r.rep (v i))‖ ≤
      (1 + Fintype.card I : ℝ) * t := by
  by_cases hg : i = x.pivot σ ∧ 1 < x.gain σ
  swap
  · specialize near i
    rw [shear, shear, ite_eq_right hg, ite_eq_right hg] at near
    exact near.trans (le_mul_of_one_le_left ht (by simp))
  rcases hg with ⟨rfl, hg⟩
  have pos := x.maximum_pos hg
  have bound (j) :
      ‖atEmb σ (x.a j) * x.shear u σ j - atEmb σ (x.a j) * x.shear v σ j‖ ≤
        x.maximum σ * t := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (x.maximum_le _ _) (near _) (norm_nonneg _) pos.le
  rw [← mul_le_mul_iff_right₀ pos]
  nth_rw 1 [← x.pivot_norm σ]
  rw [← norm_mul, mul_sub, x.reconstruct hg u, x.reconstruct hg v, h,
    sub_sub_sub_comm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  conv_rhs => rw [mul_left_comm, add_mul, one_mul]
  refine (norm_sub_le ..).trans (add_le_add (bound _) ((norm_sum_le ..).trans ?_))
  refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)

private lemma lower_aux {n} (hf : x.Enough n) {ε : ℝ} (he : 0 < ε)
    (small : (1 + Fintype.card I : ℝ) * (2 * ε) < 1) :
    ∏ σ, x.gain σ ≤
      (4 * r.C / ε + 1) ^ Fintype.card ((Γ) × I) * (x.count n : ℝ) := by
  have pos : (0 : ℝ) < Nat.card x.input := by exact_mod_cast Nat.card_pos
  have gp : 0 < ∏ σ, x.gain σ := Finset.prod_pos fun _ _ => x.gain_pos _
  rw [← mul_le_mul_iff_left₀ pos, mul_comm _ (Nat.card x.input : ℝ),
    ← le_div_iff₀ gp, mul_div_assoc, ← width_prod, mul_comm _ (x.count n : ℝ), mul_assoc]
  rw [count, ← Nat.card_coe_set_eq]
  refine pack (X := x.input) (Y := Set.range (x.run n)) (I := (Γ) × I)
    (R := fun p => x.width p.1 p.2)
    (Set.rangeFactorization (x.run n))
    (fun u p => x.shear u p.1 p.2)
    (fun p => ((starRingEnd ℂ).comp p.1, p.2)) (fun u p => x.shear_conj ..)
    (fun p => x.width_one hf p.1 p.2) r.pos one_pos he ?_ ?_
  · intro u p
    rw [mul_one]
    exact x.shear_le ..
  intro u v h near
  funext i
  rw [← r.sectionRep (u i), ← r.sectionRep (v i)]
  apply congrArg
  refine unique (c := c) (n := 0) ?_ ?_
  · have e : (1 : Word K 0) = 0 := by simpa using Word.pow_eq_zero (K := K) (n := 0)
    exact (subsingleton_of_zero_eq_one e.symm).allEq ..
  intro σ
  rw [pow_zero]
  exact (x.recover (t := 2 * ε) (x.unwrap hf (congrArg Subtype.val h)) (by positivity)
    (fun j => by simpa using near (σ, j)) i).trans_lt small

end Lower

variable (r I)

/-- Uniform upper bound, even allowing wraparound. -/
theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ (x : Box r I) n,
    (x.count n : ℝ) ≤ C * ∏ σ, x.gain σ := by
  have := r.pos
  exact ⟨_, by positivity, upper_aux⟩

/-- Uniform lower bound, given enough input digits and output precision. -/
theorem lower : ∃ C : ℝ, 0 < C ∧ ∀ (x : Box r I) n, x.Enough n →
    ∏ σ, x.gain σ ≤ C * (x.count n : ℝ) := by
  let e := (1 + Fintype.card I : ℝ)
  have he : 0 < e := by unfold e; positivity
  have := r.pos
  have h : e * (2 * (1 / 4 / e)) < 1 := by field_simp; norm_num
  exact ⟨_, by positivity, fun x _ hf => x.lower_aux hf (by positivity) h⟩

end Box
end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
