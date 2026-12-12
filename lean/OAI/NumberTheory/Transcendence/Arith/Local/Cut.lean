module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Truncated p-adic valuation ring

A slice of the valuation ring of the p-adic complex numbers, cut at valuation `L / p`.
Used in an argument reading tame inertia exponents from integral periods.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local

namespace Cut

variable (p : ℕ) [hp : Fact p.Prime]

/-- Radius corresponding to a valuation threshold. -/
def r (v : ℝ) : ℝ := (p : ℝ) ^ (-v)

include hp

theorem one_lt_p : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans (one_lt_p p)

theorem r_pos (v) : 0 < r p v := Real.rpow_pos_of_pos (p_pos p) _

theorem r_strictAnti : StrictAnti (r p) :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (one_lt_p p) (neg_lt_neg h)

theorem r_le {v w} : r p v ≤ r p w ↔ w ≤ v := (r_strictAnti p).le_iff_ge
theorem r_lt {v w} : r p v < r p w ↔ w < v := (r_strictAnti p).lt_iff_gt

omit hp in
@[simp] theorem r_zero : r p 0 = 1 := by simp [r]

@[simp] theorem r_one : r p 1 = (p : ℝ)⁻¹ := by
  rw [r, Real.rpow_neg (p_pos p).le, Real.rpow_one]

theorem r_add (v w) : r p (v + w) = r p v * r p w := by
  unfold r
  rw [neg_add, Real.rpow_add (p_pos p)]

theorem r_pow (v : ℝ) (n : ℕ) : r p v ^ n = r p (n * v) := by
  unfold r
  rw [mul_comm, ← neg_mul, Real.rpow_mul_natCast (p_pos p).le]

theorem r_surj {x : ℝ} (hx : 0 < x) : ∃ v, r p v = x := by
  refine ⟨-(Real.log x / Real.log p), ?_⟩
  rw [r, neg_neg, Real.rpow_def_of_pos (p_pos p),
    mul_div_cancel₀ _ (Real.log_pos (one_lt_p p)).ne', Real.exp_log hx]

def ideal (L : ℕ) : Ideal (integers ℂ_[p]) where
  carrier := {x | ‖x‖ ≤ r p (L / (p : ℝ))}
  zero_mem' := (norm_zero.trans_le (r_pos p _).le)
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  smul_mem' x y hy := (norm_mul_le x y).trans
    ((mul_le_of_le_one_left (norm_nonneg y) (norm_le_one x)).trans hy)

end Cut

/-- Quotient of the integers of `ℂ_[p]` cut at valuation `L / p`. -/
def Cut (p L : ℕ) [Fact p.Prime] : Type :=
  (integers ℂ_[p]) ⧸ Cut.ideal p L
deriving CommRing

namespace Cut
variable {p L : ℕ} [hp : Fact p.Prime]

/-- Truncation. -/
def mk (L : ℕ) : integers ℂ_[p] →+* Cut p L :=
  Ideal.Quotient.mk _

theorem mk_surjective : Function.Surjective (mk L (p := p)) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero {x : integers ℂ_[p]} :
    mk L x = 0 ↔ ‖x‖ ≤ r p (L / (p : ℝ)) := Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq_zero_pow {x : integers ℂ_[p]} :
    mk L x = 0 ↔ ‖x‖ ^ p ≤ (p : ℝ)⁻¹ ^ L := by
  rw [mk_eq_zero, ← r_one, r_pow, mul_one, ← pow_le_pow_iff_left₀ (norm_nonneg x)
    (r_pos p _).le hp.out.pos.ne', r_pow, mul_div_cancel₀ _ (p_pos p).ne']

theorem mk_eq {x y : integers ℂ_[p]} :
    mk L x = mk L y ↔ ‖x - y‖ ≤ r p (L / (p : ℝ)) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]

def lift (x : Cut p L) : integers ℂ_[p] := (mk_surjective x).choose

@[simp] theorem mk_lift (x : Cut p L) : mk L x.lift = x := (mk_surjective x).choose_spec

/-- Truncated valuation. -/
def val (x : Cut p L) : ℝ :=
  (r_surj p (lt_of_lt_of_le (r_pos p (L / (p : ℝ))) (le_max_left _ ‖x.lift‖))).choose

theorem r_val (x : Cut p L) : r p x.val = max (r p (L / (p : ℝ))) ‖x.lift‖ :=
  (r_surj p (lt_of_lt_of_le (r_pos p _) (le_max_left _ ‖x.lift‖))).choose_spec

theorem r_val_mk (x : integers ℂ_[p]) :
    r p (mk L x).val = max (r p (L / (p : ℝ))) ‖x‖ := by
  let z := r p (L / (p : ℝ))
  have aux {s t : integers ℂ_[p]} (h : mk L s = mk L t) : max z ‖s‖ ≤ max z ‖t‖ := by
    refine max_le (le_max_left ..) ?_
    rw [← sub_add_cancel s t]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max_right _ (mk_eq.mp h))
  rw [r_val]
  exact le_antisymm (aux (mk_lift _)) (aux (mk_lift _).symm)

theorem val_mk_ge {v : ℝ} {x : integers ℂ_[p]} :
    v ≤ (mk L x).val ↔ v ≤ L / (p : ℝ) ∧ ‖x‖ ≤ r p v := by
  rw [← r_le p, r_val_mk, max_le_iff, r_le]

theorem norm_of_val_mk_lt {x : integers ℂ_[p]}
    (h : (mk L x).val < L / (p : ℝ)) : ‖x‖ = r p (mk L x).val := by
  rcases max_choice (r p (L / (p : ℝ))) ‖x‖ with h'|h'
  · exact False.elim (((r_lt p).mpr h).ne' ((r_val_mk x).trans h'))
  · exact ((r_val_mk x).trans h').symm

theorem val_of_mk {v : ℝ} {x : integers ℂ_[p]} (hv : v ≤ L / (p : ℝ)) (hx : ‖x‖ = r p v) :
    (mk L x).val = v := by
  apply (r_strictAnti p).injective
  rw [r_val_mk, hx, max_eq_right ((r_le p).mpr hv)]

theorem val_nonneg (x : Cut p L) : 0 ≤ x.val := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact val_mk_ge.mpr ⟨by positivity, by rw [r_zero]; exact norm_le_one x⟩

theorem val_le (x : Cut p L) : x.val ≤ L / (p : ℝ) := by
  rw [← r_le p, r_val]
  exact le_max_left ..

theorem val_eq_top (x : Cut p L) : x.val = L / (p : ℝ) ↔ x = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [← (val_le _).ge_iff_eq, val_mk_ge, mk_eq_zero, and_iff_right le_rfl]

@[simp] theorem val_zero : val (0 : Cut p L) = L / (p : ℝ) := (val_eq_top _).mpr rfl

@[simp] theorem val_one : val (1 : Cut p L) = 0 := by
  rw [← map_one (mk (p := p) L)]
  exact val_of_mk (by positivity) (by rw [norm_one, r_zero])

@[simp] theorem val_neg (x : Cut p L) : val (-x) = x.val := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  apply (r_strictAnti p).injective
  rw [← map_neg, r_val_mk, r_val_mk, norm_neg]

theorem val_add_ge {x y : Cut p L} {v : ℝ} (hx : v ≤ x.val) (hy : v ≤ y.val) :
    v ≤ val (x + y) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  rw [← map_add]
  rw [val_mk_ge] at *
  exact ⟨hx.1, (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx.2 hy.2)⟩

theorem val_add (x y : Cut p L) : min x.val y.val ≤ val (x + y) :=
  val_add_ge (min_le_left ..) (min_le_right ..)

theorem norm_lift {x : Cut p L} (hx : x ≠ 0) : ‖x.lift‖ = r p x.val := by
  have h : x.val < L / (p : ℝ) := (val_le x).lt_of_ne ((val_eq_top x).not.mpr hx)
  simpa only [mk_lift] using
    (norm_of_val_mk_lt (x := x.lift) (L := L) (by rwa [mk_lift]))

theorem val_mul (x y : Cut p L) :
    val (x * y) = min (x.val + y.val) (L / (p : ℝ)) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp only [zero_mul, val_zero, min_eq_right (le_add_of_nonneg_right (val_nonneg y))]
  obtain rfl | hy := eq_or_ne y 0
  · simp only [mul_zero, val_zero, min_eq_right (le_add_of_nonneg_left (val_nonneg x))]
  apply (r_strictAnti p).injective
  rw [show x * y = mk L (x.lift * y.lift) by simp, r_val_mk,
    norm_mul, norm_lift hx, norm_lift hy, (r_strictAnti p).antitone.map_min, r_add, max_comm]

theorem le_val_mul_right (x y : Cut p L) : x.val ≤ val (x * y) := by
  rw [val_mul]
  exact le_min (le_add_of_nonneg_right (val_nonneg y)) (val_le x)

theorem le_val_mul_left (x y : Cut p L) : y.val ≤ val (x * y) := by
  rw [mul_comm]; exact le_val_mul_right ..

theorem val_of_isUnit {x : Cut p L} (hx : IsUnit x) : x.val = 0 := by
  obtain ⟨x, rfl⟩ := hx
  exact le_antisymm (by simpa using le_val_mul_right x.val x⁻¹.val) (val_nonneg x.val)

theorem val_mul_of_isUnit {x : Cut p L} (hx : IsUnit x) (y : Cut p L) : val (x * y) = y.val := by
  rw [val_mul, val_of_isUnit hx, zero_add, min_eq_left (val_le y)]

variable {ι : Type*}

theorem val_sum_ge {s : Finset ι} {f : ι → Cut p L} {v : ℝ} (hv : v ≤ L / (p : ℝ))
    (h : ∀ i ∈ s, v ≤ (f i).val) : v ≤ val (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun x => v ≤ val x) (fun _ _ => val_add_ge)
    (by simpa using hv) h

private theorem trunc_add {a b v : ℝ} (ha : 0 ≤ a) :
    min (a + min b v) v = min (a + b) v := by
  rw [add_min, min_assoc, min_eq_right (le_add_of_nonneg_left ha)]

theorem val_prod (s : Finset ι) (f : ι → Cut p L) :
    val (∏ i ∈ s, f i) = min (∑ i ∈ s, (f i).val) (L / (p : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, val_one, min_eq_left (by positivity)]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, val_mul, ih, trunc_add (val_nonneg _)]

theorem val_pow (x : Cut p L) (n : ℕ) :
    val (x ^ n) = min (n * x.val) (L / (p : ℝ)) := by
  simpa using val_prod (Finset.range n) (fun _ => x)

/-- Galois action. -/
def act (g : GQp p) : Cut p L →+* Cut p L :=
  Ideal.quotientMap _ (MulSemiringAction.toRingHom _ _ g) (by
    intro x hx
    change ‖g • x‖ ≤ r p _
    rw [show ‖g • x‖ = ‖x‖ from norm_smul_cp g x]
    exact hx)

theorem act_mk (g : GQp p) (x : integers ℂ_[p]) : act g (mk L x) = mk L (g • x) :=
  Ideal.quotientMap_mk

@[simp] theorem val_act (g : GQp p) (x : Cut p L) : (act g x).val = x.val := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  apply (r_strictAnti p).injective
  rw [act_mk, r_val_mk, r_val_mk, show ‖g • x‖ = ‖x‖ from norm_smul_cp g x]

end Cut
end OAI.NumberTheory.Transcendence.Arith.Local
