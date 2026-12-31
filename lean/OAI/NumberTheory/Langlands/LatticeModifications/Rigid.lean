module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Algebraic recognition with real precision -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rigid

open Filter Matrix
open scoped Matrix.Norms.Operator

variable {I : Type*}

def Denom (f : I → ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = d * f i

namespace Denom

lemma const (q : ℚ) : Denom (fun _ : I => q) :=
  ⟨q.den,q.den_pos,fun _ => ⟨q.num,by rw [mul_comm,q.mul_den_eq_num]⟩⟩

lemma int (f : I → ℤ) : Denom (fun i => (f i:ℚ)) :=
  ⟨1,by decide,fun i => ⟨f i,by simp⟩⟩

variable {f g : I → ℚ}

lemma add (hf : Denom f) (hg : Denom g) : Denom (fun i => f i + g i) := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨e,he,hg⟩ := hg
  refine ⟨d*e,by positivity,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hf i
  obtain ⟨w,hw⟩ := hg i
  exact ⟨e*z+d*w,by push_cast; rw [hz,hw]; ring⟩


lemma mul (hf : Denom f) (hg : Denom g) : Denom (fun i => f i * g i) := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨e,he,hg⟩ := hg
  refine ⟨d*e,by positivity,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hf i
  obtain ⟨w,hw⟩ := hg i
  exact ⟨z*w,by push_cast; rw [hz,hw]; ring⟩

lemma sum {κ : Type*} (t : Finset κ) {f : I → κ → ℚ}
    (hf : ∀ j, Denom (fun i => f i j)) :
    Denom (fun i => ∑ j ∈ t, f i j) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact add (hf j) ih

open MvPolynomial

lemma poly {κ : Type*} (p : MvPolynomial κ ℚ) {f : I → κ → ℚ}
    (hf : ∀ j, Denom (fun i => f i j)) :
    Denom (fun i => aeval (f i) p) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp only [aeval_C]
    exact const q
  | add _ _ ih jh =>
    simp only [map_add]
    exact ih.add jh
  | mul_X _ j ih =>
    simp only [map_mul,aeval_X]
    exact ih.mul (hf j)


lemma gap (hf : Denom f) :
    ∃ n : ℕ, ∀ i {T : ℝ}, 2 ≤ T → T^n * |(f i:ℝ)| ≤ 1 → f i = 0 := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d:ℝ) one_lt_two
  refine ⟨n,?_⟩
  intro i T ht h
  by_contra! hi
  have lt := (mul_lt_mul_of_pos_right (hn.trans_le (pow_le_pow_left₀ (by norm_num) ht _))
    (abs_pos.mpr (by exact_mod_cast hi))).trans_le h
  obtain ⟨z,hz⟩ := hf i
  have hz' : (z:ℝ) = d * (f i:ℝ) := by exact_mod_cast hz
  rw [← abs_of_pos (show (0:ℝ)<d by positivity), ← abs_mul, ← hz'] at lt
  have : |z| < 1 := by exact_mod_cast lt
  rw [abs_lt] at this
  rw [show z = 0 by omega,Int.cast_zero] at hz
  exact mul_ne_zero (by positivity) hi hz.symm

end Denom

open MvPolynomial

lemma poly_bound (p : MvPolynomial I ℚ) :
    ∃ n : ℕ, ∀ {T ε : ℝ}, 2 ≤ T → 0 ≤ ε →
    ∀ {x y : I → ℝ}, (∀ i, |x i| ≤ T^3) → (∀ i, |y i| ≤ T^3) →
    (∀ i, |x i - y i| ≤ T^2*ε) →
    |aeval x p| ≤ T^n ∧ |aeval x p - aeval y p| ≤ T^n*ε := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |(q:ℝ)| one_lt_two
    refine ⟨n,?_⟩
    intro T ε ht hε x y _ _ _
    rw [aeval_C,aeval_C,sub_self,abs_zero]
    exact ⟨hn.le.trans (pow_le_pow_left₀ (by norm_num) ht _),by positivity⟩
  | add p q ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    refine ⟨max n m + 1,?_⟩
    intro T ε ht hε x y hx hy h
    obtain ⟨h₁,h₂⟩ := hn ht hε hx hy h
    obtain ⟨h₃,h₄⟩ := hm ht hε hx hy h
    have hs : T^n + T^m ≤ T^(max n m+1) := by
      have ht' : 1 ≤ T := by linarith
      rw [pow_succ]
      refine (add_le_add (pow_le_pow_right₀ ht' (le_max_left n m))
        (pow_le_pow_right₀ ht' (le_max_right n m))).trans ?_
      rw [← mul_two]
      gcongr
    rw [map_add,map_add,add_sub_add_comm]
    refine ⟨(abs_add_le ..).trans ((add_le_add h₁ h₃).trans hs),
      (abs_add_le ..).trans ((add_le_add h₂ h₄).trans ?_)⟩
    rw [← add_mul]; gcongr
  | mul_X p i ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+3+1,?_⟩
    intro T ε ht hε x y hx hy h
    obtain ⟨h₁,h₂⟩ := hn ht hε hx hy h
    have ht' : 1 ≤ T := by linarith
    rw [map_mul,map_mul,aeval_X,aeval_X,abs_mul]
    constructor
    · refine (mul_le_mul h₁ (hx i) (abs_nonneg _) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ ht' (Nat.le_succ _)
    rw [← sub_add_sub_cancel ((aeval x) p * x i) ((aeval x) p * y i), ← mul_sub, ← sub_mul]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ T^n * (T^3 * ε) + (T^n * ε) * T^3 := by
        rw [abs_mul,abs_mul]
        have hx' : |x i - y i| ≤ T^3 * ε := (h i).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' (by decide)) hε)
        gcongr; exact hy i
      _ = 2 * (T^(n+3) * ε) := by ring
      _ ≤ _ := by rw [pow_succ' T (n+3),mul_assoc T]; gcongr

lemma snap {κ : Type*} (p : MvPolynomial κ ℚ) {f : I → κ → ℚ}
    (hf : ∀ j, Denom (fun i => f i j)) :
    ∀ᶠ e : ℕ in atTop, ∀ i {T ε : ℝ}, 2 ≤ T → 0 ≤ ε → T^e * ε ≤ 1 →
    ∀ {y : κ → ℝ}, (∀ j, |y j| ≤ T^2) →
    (∀ j, |(f i j:ℝ) - y j| ≤ T^2*ε) →
    aeval y p = 0 → aeval (f i) p = 0 := by
  obtain ⟨n,hn⟩ := (Denom.poly p hf).gap
  obtain ⟨m,hm⟩ := poly_bound p
  filter_upwards [eventually_ge_atTop (n+m)] with e he i T ε ht hε h y hy hx hz
  have ht' : 1 ≤ T := by linarith
  have hε' : ε ≤ 1 := (le_mul_of_one_le_left hε (one_le_pow₀ ht')).trans h
  have hx' j : |(f i j:ℝ)| ≤ T^3 := by
    calc
      _ ≤ |(f i j:ℝ) - y j| + |y j| := by simpa using abs_add_le ((f i j:ℝ)-y j) (y j)
      _ ≤ T^2*ε + T^2 := add_le_add (hx j) (hy j)
      _ ≤ T^3 := by
        rw [show T^2*ε + T^2 = T^2*(ε+1) by ring,pow_succ T 2]
        gcongr
        linarith
  obtain ⟨_,hb⟩ := hm ht hε hx'
    (fun j => (hy j).trans (pow_le_pow_right₀ ht' (by decide))) hx
  rw [hz,sub_zero] at hb
  have heq : ((aeval (f i)) p : ℝ) = aeval (fun j => (f i j:ℝ)) p :=
    AlgHom.congr_fun (comp_aeval (f i) (Algebra.ofId ℚ ℝ)) p
  apply hn i ht
  rw [heq]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' he) hε).trans h


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rationalMap (dx dy : GL ι ℚ) (Z : Matrix ι ι ℤ) : Matrix ι ι ℚ :=
  dy.val * Z.map (Int.castRingHom ℚ) * (dx⁻¹).val

lemma rational_denom (dx dy : GL ι ℚ) (i j) :
    Denom (fun Z => rationalMap dx dy Z i j) := by
  simp_rw [rationalMap,mul_apply]
  refine Denom.sum _ fun _ => Denom.mul (Denom.sum _ fun _ =>
    Denom.mul (Denom.const _) ?_) (Denom.const _)
  exact Denom.int _

lemma entry_le (A : Matrix ι ι ℝ) (i j) : |A i j| ≤ ‖A‖ := by
  simpa [mulVec_single, Pi.norm_single] using
    (norm_le_pi_norm _ i).trans (linfty_opNorm_mulVec A (Pi.single j 1))

lemma snap_matrix (p : MvPolynomial (ι × ι) ℚ) (dx dy : GL ι ℚ) :
    ∀ᶠ e : ℕ in atTop, ∀ {T ε : ℝ}, 2 ≤ T → 0 ≤ ε → T^e * ε ≤ 1 →
    ∀ {A B : GL ι ℝ}, ‖A.val‖ ≤ T → ‖(B⁻¹).val‖ ≤ T →
    ∀ {Z}, ‖1 - B.val * (rationalMap dx dy Z).map (algebraMap ℚ ℝ) * (A⁻¹).val‖ ≤ ε →
      aeval (fun j => ((B⁻¹).val * A.val) j.1 j.2) p = 0 →
        aeval (fun j => rationalMap dx dy Z j.1 j.2) p = 0 := by
  filter_upwards [snap p (fun j => rational_denom dx dy j.1 j.2)] with e he
    T ε ht hp h A B ha hb Z hZ hw
  refine he _ ht hp h (fun j => (entry_le ..).trans ?_) (fun j => ?_) hw
  · rw [sq]
    exact (norm_mul_le ..).trans (mul_le_mul hb ha (norm_nonneg _) (by positivity))
  let X := (rationalMap dx dy Z).map (algebraMap ℚ ℝ)
  rw [abs_sub_comm]
  change |((B⁻¹).val * A.val - X) _ _| ≤ _
  rw [show (B⁻¹).val * A.val - X =
      (B⁻¹).val * (1 - B.val * X * (A⁻¹).val) * A.val by
        rw [mul_sub,sub_mul,mul_one]
        simp [mul_assoc]]
  rw [sq,mul_right_comm T T]
  exact (entry_le ..).trans ((norm_mul_le ..).trans
    (mul_le_mul ((norm_mul_le ..).trans (mul_le_mul hb hZ (norm_nonneg _) (by positivity)))
      ha (norm_nonneg _) (by positivity)))

end OAI.NumberTheory.Langlands.LatticeModifications.Rigid
