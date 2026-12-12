module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagOperators
import OAI.NumberTheory.Transcendence.Shared.JetMat

/-!
# Binomial transforms of polylogarithmic moments

Extract homogeneous coefficients of each sheet residue. A binomial transform
re-centers the moment sequence under a shift for each letter.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open MvPolynomial Matrix

variable {A B : Type*} [CommRing A]

section binomialShift

def binomialShift (x : A) : (ℕ → A) →ₗ[A] (ℕ → A) where
  toFun f n := ∑ k ∈ Finset.range (n+1), n.choose k * x^(n-k) * f k
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [Finset.mul_sum, mul_left_comm c]

variable (x y : A) (f : ℕ → A) (n : ℕ)

lemma binomialShift_apply :
    binomialShift x f n = ∑ k ∈ Finset.range (n+1), n.choose k * x^(n-k) * f k := rfl

lemma map_binomialShift [CommRing B] {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) :
    φ (binomialShift x f n) = binomialShift (φ x) (φ ∘ f) n := by
  simp [binomialShift_apply]

lemma binomialShift_apply_of_lt {m} (h : n < m) :
    binomialShift x f n = ∑ k ∈ Finset.range m, n.choose k * x^(n-k) * f k := by
  refine Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt hk]; simp

@[simp] lemma binomialShift_apply_zero : binomialShift x f 0 = f 0 := by simp [binomialShift_apply]

private lemma binomialShift_fin (m) :
    binomialShift x f ∘ (Fin.val : Fin m → ℕ) = (translateMat m m x)ᵀ *ᵥ (f ∘ Fin.val) := by
  funext i
  rw [Function.comp_apply, binomialShift_apply_of_lt _ _ _ i.isLt, ← Fin.sum_univ_eq_sum_range]
  simp [mulVec, dotProduct, translateMat_apply]

@[simp] lemma binomialShift_zero : binomialShift 0 f = f := by
  funext n
  simpa using congrFun (binomialShift_fin 0 f (n+1)) (Fin.last n)

lemma binomialShift_binomialShift : binomialShift x (binomialShift y f) = binomialShift (x+y) f := by
  funext n
  have : binomialShift x (binomialShift y f) ∘ (Fin.val : Fin (n+1) → ℕ) =
      binomialShift (x+y) f ∘ Fin.val := by
    rw [binomialShift_fin, binomialShift_fin, binomialShift_fin, mulVec_mulVec, ← transpose_mul,
      translateMat_mul le_rfl, add_comm y]
  exact congrFun this (Fin.last n)

lemma binomialShift_pow : binomialShift x (fun k => y^k) n = (x+y)^n := by
  rw [binomialShift_apply, add_comm x, add_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

end binomialShift

lemma translate_dot_X {Q : Type*} (v : Q → A) (a : Q →₀ ℕ) :
    translate v (dot a X) = C (dot a v) + dot a X := by
  simp [dot_sum_support, mul_add, Finset.sum_add_distrib]

namespace Shape

variable (s : Shape) (c : s.Code) (a : s.Q →₀ ℕ)

/-- Homogeneous for `k`, i.e., degree below level by exactly `k+1`. -/
def PureGap (k : ℕ) (h : s.Lifts A) : Prop :=
  ∀ o i, ∀ m ∈ (h o i).support, m.degree + (k+1) = s.level i

section

variable {s} {k : ℕ} {h : s.Lifts A}

lemma PureGap.low (hh : s.PureGap k h) : s.Low h := by
  intro o i
  rw [← Nat.le_sub_one_iff_lt (s.level_pos i), totalDegree_le_iff]
  intro m hm
  have := hh o i m hm
  omega

lemma PureGap.gap (hh : s.PureGap k h) {i j} (hij : s.cross h i j ≠ 0) :
    s.grade (.inl i) = s.grade (.inr j) + (k+1) := by
  rw [cross_apply, ← mem_support_iff] at hij
  obtain ⟨j',m,hm,he⟩ := s.spoke_degree hij
  have hi := s.grade_add_idx (.inl i)
  have hj := s.grade_add_idx (.inr j)
  rw [idx_inl] at hi
  rw [idx_inr] at hj
  have := hh _ _ _ hm
  omega

lemma PureGap.smul (hh : s.PureGap k h) (x : A) : s.PureGap k (x • h) :=
  fun o i m hm => hh o i m (support_smul (a := x) hm)

end

/-- Homogeneous coefficient (of `(-b)^k` in `res`). -/
def residueCoefficient (k : ℕ) : s.Lifts A :=
  fun o i => ((↑((c o i).coeff a) : A) * (s.level i - 1).choose k) •
    dot a X ^ (s.level i - 1 - k)

lemma pureGap_residueCoefficient (k) : s.PureGap k (s.residueCoefficient (A := A) c a k) := by
  intro o i m hm
  unfold residueCoefficient at hm
  by_cases hk : s.level i - 1 < k
  · simp [Nat.choose_eq_zero_of_lt hk] at hm
  have := degree_dot_pow (support_smul hm)
  have := s.level_pos i
  omega

lemma low_residueCoefficient (k) : s.Low (s.residueCoefficient (A := A) c a k) :=
  (s.pureGap_residueCoefficient c a k).low

def momentLift : (ℕ → A) →ₗ[A] s.Lifts A where
  toFun f := ∑ k ∈ Finset.range s.R, f k • s.residueCoefficient c a k
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' x _ := by simp [Finset.smul_sum, mul_smul]

variable (f : ℕ → A)

lemma momentLift_sum :
    s.momentLift c a f = ∑ k ∈ Finset.range s.R, f k • s.residueCoefficient c a k := rfl

lemma low_momentLift : s.Low (s.momentLift c a f) :=
  Low.sum fun k _ => (s.low_residueCoefficient c a k).smul _

lemma momentLift_apply (o i) :
    s.momentLift c a f o i =
      C (↑((c o i).coeff a) : A) * binomialShift (dot a X) (C ∘ f) (s.level i - 1) := by
  have h : s.level i - 1 < s.R := by
    have := s.level_le i; have := s.level_pos i; omega
  rw [momentLift_sum, binomialShift_apply_of_lt _ _ _ h, Finset.mul_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [residueCoefficient, smul_eq_C_mul]
  ring

lemma shift_momentLift (v : s.Q → A) :
    s.shift v (s.momentLift c a f) = s.momentLift c a (binomialShift (dot a v) f) := by
  funext o i
  rw [shift_apply, momentLift_apply, map_mul, translate_C, map_binomialShift, translate_dot_X,
    show translate v ∘ (C ∘ f) = C ∘ f by ext; simp]
  rw [momentLift_apply, show C ∘ binomialShift (dot a v) f =
      binomialShift (C (dot a v)) (C (σ := s.Q) ∘ f) from funext fun _ => map_binomialShift ..,
    binomialShift_binomialShift, add_comm (dot _ _)]

lemma res_momentLift (b : A) :
    s.res c a b = s.momentLift c a (fun k => (-b)^k) := by
  funext o i
  rw [res, momentLift_apply, show C ∘ (fun k : ℕ => (-b)^k) = fun k =>
    (-C (σ := s.Q) b)^k by ext; simp, binomialShift_pow, sub_eq_add_neg]

lemma res_sum (b : A) :
    s.res c a b = ∑ k ∈ Finset.range s.R, (-b)^k • s.residueCoefficient c a k := by
  rw [res_momentLift, momentLift_sum]

lemma low_res (b : A) : s.Low (s.res c a b) := by
  rw [res_momentLift]; exact s.low_momentLift _ _ _

lemma shift_res (v : s.Q → A) (b : A) :
    s.shift v (s.res c a b) = s.res c a (b - dot a v) := by
  rw [res_momentLift, shift_momentLift, res_momentLift]
  congr 1; funext k
  rw [binomialShift_pow, neg_sub, sub_eq_add_neg]

lemma pureGap_res_zero : s.PureGap 0 (s.res c a (0 : A)) := by
  have he : s.res c a (0 : A) = s.residueCoefficient c a 0 := by
    funext o i
    simp [res, residueCoefficient, smul_eq_C_mul]
  rw [he]
  exact s.pureGap_residueCoefficient _ _ _

end Shape

section centered

local notation "τ" => tatePeriod

/-- Moment sequence at the center, order k+1 at index k. -/
def centeredMoment (w : ℂ) (k : ℕ) : ℂ :=
  k.factorial * (li (k+1) (spin w) / τ ^ (k+1))

/-- Uncentered moments in the standard branch. -/
def uncenteredMoment (w : ℂ) := binomialShift (-w) (centeredMoment w)

lemma factor_centeredMoment {r j} (hj : j < r) (w : ℂ) :
    factor r j (spin w) = (r-1).choose (r-1-j) * centeredMoment w (r-1-j) := by
  rw [factor, centeredMoment, show r-1-j+1 = r-j by omega,
      Nat.choose_symm (Nat.le_sub_one_of_lt hj)]
  have h : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [div_eq_iff h, ← Nat.choose_mul_factorial_mul_factorial (Nat.le_sub_one_of_lt hj)]
  simp only [Nat.cast_mul]; ring

lemma binomialShift_centeredMoment {Q : Type*} {r : ℕ} (hr : 0 < r) (x : MvPolynomial Q ℂ) (w : ℂ) :
    binomialShift x (C ∘ centeredMoment w) (r - 1) =
      ∑ j ∈ Finset.range r, C (factor r j (spin w)) * x ^ j := by
  rw [binomialShift_apply, Nat.sub_add_cancel hr, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [show r-1-(r-1-j) = j by omega, Function.comp_apply, factor_centeredMoment hj,
    map_mul, map_natCast]
  ring

end centered

namespace Shape

variable (s : Shape) (c : s.Code)

def mix : ((s.Q →₀ ℕ) → ℕ → A) →ₗ[A] s.Lifts A where
  toFun f := ∑ a ∈ s.support c, s.momentLift c a (f a)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma mix_sum (f) :
    s.mix (A := A) c f = ∑ a ∈ s.support c, s.momentLift c a (f a) := rfl

lemma low_mix (f) : s.Low (s.mix (A := A) c f) :=
  Low.sum fun _ _ => s.low_momentLift _ _ _

lemma shift_mix (v : s.Q → A) (f) :
    s.shift v (s.mix c f) = s.mix c (fun a => binomialShift (dot a v) (f a)) := by
  simp only [mix_sum, map_sum, shift_momentLift]

lemma lifts_mix (ℓ) :
    s.lifts c ℓ = s.mix c (fun a => centeredMoment (dot a ℓ)) := by
  funext o i
  rw [lifts, lift, qLift_support _ (s.support_subset ..),
    mix_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← spin_dot, momentLift_apply, binomialShift_centeredMoment (s.level_pos i)]

lemma lifts_uncentered (ℓ) :
    s.shift (-ℓ) (s.lifts c ℓ) = s.mix c (fun a => uncenteredMoment (dot a ℓ)) := by
  rw [lifts_mix, shift_mix]
  simp [uncenteredMoment, dot_sum]

lemma flag_uncentered (ℓ) :
    s.flag c ℓ = s.shear (-(s.mix c (fun a => uncenteredMoment (dot a ℓ)))) * s.trans ℓ := by
  rw [flag, (s.low_lifts c ℓ).model_eq, lifts_uncentered]

end Shape

section scale

open PolyAction

lemma monoEval_smul {Q : Type*} (m : Q →₀ ℕ) (χ : A) (v : Q → A) :
    monoEval m (χ • v) = χ ^ m.degree * monoEval m v :=
  evalVec_smul χ v ⟨m,le_rfl⟩

lemma center_smul {Q : Type*} [Fintype Q] [DecidableEq Q] (d) (χ : A) (v : Q → A)
    (i j) :
    center d (χ • v) i j =
      χ ^ (j.val.degree - i.val.degree) * center d v i j := by
  by_cases h : i.val ≤ j.val
  · have he : (j.val-i.val).degree = j.val.degree - i.val.degree := by
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
      rw [map_add] at this; omega
    rw [center_apply, ← smul_neg, monoEval_smul, he, mul_left_comm, center_apply]
  · rw [center_zero_of_not_le _ h, center_zero_of_not_le _ h, mul_zero]

namespace Shape

variable (s : Shape) (χ : A)

lemma grade_sub (i j) : s.grade i - s.grade j = s.idx j - s.idx i := by
  have := s.grade_add_idx i; have := s.grade_add_idx j; omega

lemma outMat_smul (v) (i j) :
    s.outMat (χ • v) i j = χ ^ (s.grade (.inl i) - s.grade (.inl j)) * s.outMat v i j := by
  simp [grade_sub, outMat_apply, center_smul, mul_ite]

lemma inMat_smul (v : s.Q → A) (i j) :
    s.inMat (χ • v) i j = χ ^ (s.grade (.inr i) - s.grade (.inr j)) * s.inMat v i j := by
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j <;> simp [inMat, h]
  · simp [inMat]
  · simp [inMat]
  · simp [inMat, grade_sub, show (χ • v) ∘ s.sel = χ • (v ∘ s.sel) from rfl,
      center_smul, Nat.add_sub_add_left]

lemma transMat_smul (v : s.Q → A) (i j) :
    s.transMat (χ • v) i j = χ ^ (s.grade i - s.grade j) * s.transMat v i j := by
  cases i <;> cases j <;> simp [transMat, outMat_smul, inMat_smul]

lemma scaleMat_mul_transMat (v : s.Q → A) :
    s.scaleMat χ * s.transMat v = s.transMat (χ • v) * s.scaleMat χ := by
  ext i j
  rw [scaleMat, diagonal_mul, mul_diagonal, transMat_smul,
    mul_comm _ (χ ^ s.grade j), ← mul_assoc, ← pow_add]
  by_cases he : s.transMat v i j = 0
  · simp [he]
  have h : s.grade j ≤ s.grade i := by
    by_cases hij : i = j
    · exact hij ▸ le_rfl
    exact (s.transMat_raises v hij he).le
  rw [Nat.add_sub_cancel' h]

lemma scale_mul_trans (χ : Aˣ) (v : s.Q → A) :
    s.scale χ * s.trans v = s.trans ((χ : A) • v) * s.scale χ :=
  Units.ext (s.scaleMat_mul_transMat (χ : A) v)

def Scales (h k : s.Lifts A) : Prop :=
  ∀ i j, χ ^ s.grade (.inl i) * s.cross h i j =
    s.cross k i j * χ ^ s.grade (.inr j)

variable {s χ} {h k : s.Lifts A}

lemma Scales.shear {χ : Aˣ} (hh : s.Scales (χ : A) h k) :
    s.scale χ * s.shear h = s.shear k * s.scale χ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_scale, scaleMat, val_shear, val_shear]
  ext i j
  rw [diagonal_mul, mul_diagonal]
  rcases i with i | i <;> rcases j with j | j
  · by_cases he : i = j <;> simp [shearMat, he]
  · exact hh _ _
  · simp [shearMat]
  · by_cases he : i = j <;> simp [shearMat, he]

lemma Scales.sum {ι : Type*} {t : Finset ι} {f g : ι → s.Lifts A}
    (hf : ∀ i ∈ t, s.Scales χ (f i) (g i)) :
    s.Scales χ (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  intro i j
  simp only [map_sum, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => hf a ha i j

lemma Scales.smul (hh : s.Scales χ h k) (x : A) :
    s.Scales χ (x • h) (x • k) := by
  intro i j
  simp [mul_left_comm _ x, hh i j, mul_assoc]

variable (χ)

lemma PureGap.scales {n : ℕ} (hh : s.PureGap n h) :
    s.Scales χ h (χ^(n+1) • h) := by
  intro i j
  rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : s.cross h i j = 0
  · simp [hij]
  rw [hh.gap hij, pow_add, mul_assoc, mul_comm]

variable (s)

lemma scales_momentLift (c : s.Code) (a) (f) :
    s.Scales χ (s.momentLift c a f) (s.momentLift c a (fun k => f k * χ^(k+1))) := by
  rw [momentLift_sum, momentLift_sum]
  refine Scales.sum fun k _ => ?_
  rw [mul_smul]
  exact ((s.pureGap_residueCoefficient c a k).scales χ).smul _

lemma scales_res (c : s.Code) (a b) :
    s.Scales χ (s.res c a b) (χ • s.res c a (χ*b)) := by
  rw [res_momentLift, res_momentLift, ← map_smul]
  have he : χ • (fun k : ℕ => (-(χ*b))^k) = fun k => (-b)^k * χ^(k+1) := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_pow, pow_succ]
    ring
  rw [he]
  exact s.scales_momentLift χ c a _

end Shape

end scale

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
