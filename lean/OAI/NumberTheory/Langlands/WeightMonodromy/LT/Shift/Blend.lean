module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Cell
public import OAI.ArithmeticGeometry.Langlands.House.Coordinates
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits

/-!
# Monomial slots

Binomial transform handling affine substitutions.
Integral exact calculation for translations; real calculation
for bounded moves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open Real NumberField

variable {k : ℕ} {I : Type}

section

variable {R : Type} [CommRing R]

def blend (s t : R) :
    (Fin k × I → R) →+ (Fin k × I → R) where
  toFun v l := ∑ j : Fin k, (t^j.val*s^(l.1.val-j.val)*l.1.val.choose j.val) * v (j, l.2)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]

def ray (x : R) (v : I → R) (l : Fin k × I) : R := x^l.1.val * v l.2

lemma blend_ray (s t x : R) (v : I → R) :
    blend s t (ray (k := k) x v) = ray (s+t*x) v := by
  funext l
  dsimp [blend, ray]
  rw [add_comm s, add_pow, Finset.sum_mul]
  let f j := (t*x)^j*s^(l.1.val-j)*l.1.val.choose j * v l.2
  have e := Finset.sum_subset (f := f) (Finset.range_mono (show l.1.val+1 ≤ k from l.1.isLt))
    (fun j _ hj => by
      simp [f, Nat.choose_eq_zero_of_lt (show l.1.val < j from by simp at hj; omega)])
  rw [e, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold f
  ring

end

def strength (k : ℕ) := (k:ℝ)*2^k

lemma norm_blend [Fintype I] {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (v : Fin k × I → ℝ) :
    ‖blend s t v‖ ≤ strength k*‖v‖ := by
  unfold strength
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  dsimp [blend]
  rw [mul_assoc]
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_sum_le _ _)
  convert (Finset.sum_le_sum (g:= fun _ => 2^k*‖v‖) (fun j _ => ?_)) using 1
  · simp
  rw [norm_mul]
  refine mul_le_mul ?_ (norm_le_pi_norm ..) (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_natCast]
  refine (mul_le_of_le_one_left (Nat.cast_nonneg _) ?_).trans ?_
  · exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) ht)).trans (pow_le_one₀ (abs_nonneg _) hs)
  exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) l.1.isLt.le)

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (E) in abbrev Axis := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
variable (E) in abbrev basis := RingOfIntegers.basis E

theorem axis_card : Fintype.card (Axis E) = Module.finrank ℚ E := by
  rw [← Fintype.card_congr (equivReindex E)]
  exact NumberField.Embeddings.card ..

variable (E) in abbrev Slot (k : ℕ) := Fin k × Axis E

def coords : 𝓞 E →+ Axis E → ℝ where
  toFun x i := (basis E).equivFun x i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

variable (E) in
def axisFactor : ℝ := (House.coordinate_bounds E).choose

lemma factor_one : 1 ≤ axisFactor E := (House.coordinate_bounds E).choose_spec.1

lemma coords_val (x : 𝓞 E) (i) :
    |coords x i| ≤ axisFactor E * house (x:E) := by
  have h := ((House.coordinate_bounds E).choose_spec.2 x).1
  have := norm_le_pi_norm ((basis E).equivFun x) i
  rw [Int.norm_eq_abs] at this
  exact this.trans h

variable (c : Codec E K) {a : ℕ}

def stream (k : ℕ) (x : ℝ) (m : Word K a) : Slot E k → ℝ := ray x (coords (c.τ m))
def iray (k : ℕ) (z : ℤ) (m : Word K a) : Slot E k → ℤ := ray z ((basis E).equivFun (c.τ m))

lemma iray_cast (z : ℤ) (m : Word K a) (l) :
    (iray c k z m l : ℝ) = stream c k z m l := by
  simp [iray, stream, ray, coords]

def reduceBy (u : Fin k → Word K a) : (Slot E k → ℤ) →+ (Fin k → Word K a) where
  toFun v j := u j * c.red a ((basis E).equivFun.symm fun i => v (j, i))
  map_zero' := by
    ext j
    change _ * c.red a ((basis E).equivFun.symm 0) = 0
    simp
  map_add' v w := by
    funext j
    change _ * c.red a ((basis E).equivFun.symm ((fun i => v (j, i))+(fun i => w (j, i)))) = _
    rw [map_add, map_add, mul_add]
    rfl

lemma reduceBy_iray (u : Fin k → Word K a) (z : ℤ) (m : Word K a) (j) :
    reduceBy c u (iray c k z m) j = m * (u j * z^j.val) := by
  change u j * c.red a ((basis E).equivFun.symm
    ((z^j.val) • ((basis E).equivFun (c.τ m)))) = _
  rw [map_zsmul, map_zsmul, LinearEquiv.symm_apply_apply, c.red_τ, zsmul_eq_mul, Int.cast_pow]
  ring

lemma blend_stream (s t x : ℝ) (m : Word K a) :
    blend s t (stream c k x m) = stream c k (s+t*x) m := blend_ray ..

lemma blend_iray (s x : ℤ) (m : Word K a) :
    blend s 1 (iray c k (x-s) m) = iray c k x m := by
  simp [iray, blend_ray]

lemma stream_val (x : ℝ) (m : Word K a) (l) :
    |stream c k x m l| ≤ |x|^l.1.val * (axisFactor E * house (c.τ m:E)) := by
  rw [stream, ray, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (coords_val ..) (by positivity)

def actionRow (i : Axis E) : 𝓞 E →+ (Axis E → ℝ) where
  toFun x l := coords (x*basis E l) i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]

lemma coords_mul (x y : 𝓞 E) (i) : coords (x*y) i = actionRow i x ⬝ᵥ coords y := by
  conv_lhs => rw [← (basis E).sum_repr y]
  rw [Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, map_zsmul, Pi.smul_apply, zsmul_eq_mul, mul_comm]
  rfl

lemma action_val (x : 𝓞 E) (i l) :
    |actionRow i x l| ≤ axisFactor E * (house (x:E) * house (basis E l:E)) := by
  refine (coords_val ..).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans factor_one))
  simpa using house_mul_le (x:E) (basis E l:E)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
