module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Action
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic

/-!
# A finite theta family

To transform theta and its fiber derivatives, pull back via W to
complexified homology, incorporating an exponential quadratic factor
to make automorphy multipliers independent of the fiber coordinate.

We define a finite family for each denominator N, allowing a root of
unity. `Good` is a predicate on a modular transformation at a point:
each family member transforms to some family member times a scalar
common to the family (with specified norm). This can be tested just
on theta of zero characteristic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Complex (I)
open Real (pi)
variable {g : ℕ} {τ : Mat g}

/-- Vectors in complexified homology. -/
abbrev Vect (g : ℕ) := Idx g → ℂ

variable {R : Type*}

abbrev fstV (v : Idx g → R) : Fin g → R := v ∘ Sum.inl
abbrev sndV (v : Idx g → R) : Fin g → R := v ∘ Sum.inr

lemma W_mulVec (τ : Mat g) (v : Vect g) :
    W τ *ᵥ v = τ *ᵥ fstV v + sndV v := by
  simp [W, fromCols_mulVec, fstV, sndV]

lemma pair_blocks [CommRing R] (v w : Idx g → R) :
    v ⬝ᵥ J (Fin g) R *ᵥ w = sndV v ⬝ᵥ fstV w - fstV v ⬝ᵥ sndV w := by
  simp [J, fromBlocks_mulVec, dotProduct_block, neg_mulVec, fstV, sndV, sub_eq_add_neg, add_comm]

lemma pull_dot {m n : Type*} [Fintype m] [Fintype n] [CommRing R]
    (A : Matrix m n R) (v w) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Aᵀ *ᵥ w := by rw [dotProduct_mulVec, vecMul_transpose]

lemma Gamma.pair_mx (P : Gamma g) [CommRing R] (v w) :
    (P.mx R *ᵥ v) ⬝ᵥ J (Fin g) R *ᵥ (P.mx R *ᵥ w) = v ⬝ᵥ J (Fin g) R *ᵥ w := by
  rw [pull_dot, mulVec_mulVec, mulVec_mulVec, P.mx_J']

lemma fstV_add [Add R] (v w : Idx g → R) : fstV (v + w) = fstV v + fstV w := rfl
lemma sndV_add [Add R] (v w : Idx g → R) : sndV (v + w) = sndV v + sndV w := rfl
@[simp] lemma fstV_zero [Zero R] : fstV (0 : Idx g → R) = 0 := rfl
@[simp] lemma sndV_zero [Zero R] : sndV (0 : Idx g → R) = 0 := rfl
@[simp] lemma fstV_elim (x y : Fin g → R) : fstV (Sum.elim x y) = x := rfl
@[simp] lemma sndV_elim (x y : Fin g → R) : sndV (Sum.elim x y) = y := rfl

/-- Fiberwise functions depending on τ. -/
abbrev JacFn (g : ℕ) := Mat g → Vect g → ℂ

def expi (z : ℂ) : ℂ := Complex.exp (pi * I * z)

@[simp] lemma expi_zero : expi 0 = 1 := by simp [expi]

lemma expi_add (z w) : expi (z + w) = expi z * expi w := by
  simp [expi, mul_add, Complex.exp_add]

lemma expi_neg (z) : expi (-z) = (expi z)⁻¹ := by simp [expi, Complex.exp_neg]

lemma expi_two_int (n : ℤ) : expi (2 * n) = 1 := by
  rw [expi, show (pi : ℂ) * I * (2 * n) = n * (2 * pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma expi_pow (z) (n : ℕ) : expi z ^ n = expi (n * z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, expi_add]

def thetaQuad (τ : Mat g) (w : Vect g) : ℂ := fstV w ⬝ᵥ W τ *ᵥ w

/-- Pullback including quadratic factor. -/
def thetaF (u : Vect g) : JacFn g :=
  fun τ w => expi (thetaQuad τ w) * θ (fstV u) (sndV u) τ (W τ *ᵥ w)

def TChar.vec (χ : TChar g) : Vect g := fun i => (Sum.elim χ.1 χ.2 i : ℚ)

lemma thetaF_vec (χ : TChar g) (τ : Mat g) (w : Vect g) :
    thetaF χ.vec τ w = expi (thetaQuad τ w) * θχ χ τ (W τ *ᵥ w) := rfl

lemma thetaF_const (χ : TChar g) (τ : Mat g) : thetaF χ.vec τ 0 = θ₀ χ τ := by
  simp [thetaF_vec, thetaQuad, θ₀]

lemma thetaF_shift (h : τ.IsSymm) (v u w : Vect g) :
    thetaF (v + u) τ w =
      expi (fstV u ⬝ᵥ (sndV u + sndV v + sndV v)) *
        expi (w ⬝ᵥ J (Fin g) ℂ *ᵥ u) * thetaF v τ (w + u) := by
  have sym := quad_transpose τ (fstV w) (fstV u)
  rw [h.eq] at sym
  unfold thetaF
  rw [fstV_add, sndV_add, θ_shift h, ← W_mulVec, ← mulVec_add, ← mul_assoc]
  conv_rhs => rw [← mul_assoc, ← expi_add, ← expi_add]
  congr 1
  unfold expi θexp
  rw [← Complex.exp_add]
  congr 1
  simp only [thetaQuad, fstV_add, mulVec_add, W_mulVec, pair_blocks,
    add_dotProduct, dotProduct_add, sym, dotProduct_comm (sndV w)]
  ring

lemma thetaF_shift_int (τ : Mat g) (u w : Vect g) (v : Idx g → ℤ) :
    thetaF (u + iv ℂ v) τ w =
      expi (fstV u ⬝ᵥ (iv ℂ (sndV v) + iv ℂ (sndV v))) * thetaF u τ w := by
  unfold thetaF
  rw [fstV_add, sndV_add]
  erw [θ_shift_int _ _ _ _ (fstV v) (sndV v), mul_left_comm]
  rw [expi, dotProduct_add]
  congr 2
  ring!

variable {m n : Type*} {N : ℕ}

/-- Denominator dividing N. -/
def Level (N : ℕ) (u : n → ℂ) : Prop := ∃ v, (N : ℂ) • u = iv ℂ v

lemma Level.zero : Level N (0 : n → ℂ) := ⟨0, by simp⟩

lemma Level.add {u v : n → ℂ} (hu : Level N u) (hv : Level N v) : Level N (u + v) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  exact ⟨x + y, by rw [smul_add, hx, hy, iv_add]⟩

lemma level_iv (x : n → ℤ) : Level N (iv ℂ x) :=
  ⟨(N : ℤ) • x, by rw [iv_zsmul, Int.cast_natCast]⟩

lemma Level.fst {u : Vect g} (hu : Level N u) : Level N (fstV u) := by
  obtain ⟨x,hx⟩ := hu
  exact ⟨fstV x, congrArg fstV hx⟩

lemma Level.snd {u : Vect g} (hu : Level N u) : Level N (sndV u) := by
  obtain ⟨x,hx⟩ := hu
  exact ⟨sndV x, congrArg sndV hx⟩

lemma Level.mx {u : Vect g} (hu : Level N u) (P : Gamma g) : Level N (P.mx ℂ *ᵥ u) := by
  obtain ⟨x,hx⟩ := hu
  exact ⟨P.val *ᵥ x, by rw [← mulVec_smul, hx, P.iv_val]⟩

lemma Level.dot_pow [Fintype n] {u v : n → ℂ} (hu : Level N u) (hv : Level N v) :
    expi (u ⬝ᵥ v) ^ (2 * N ^ 2) = 1 := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  rw [expi_pow, ← expi_two_int (x ⬝ᵥ y), ← iv_dot, ← hx, ← hy,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  congr 1
  ring

lemma Level.real {u : n → ℂ} (hu : Level N u) (hN : N ≠ 0) :
    ∃ x : n → ℝ, u = Complex.ofReal ∘ x := by
  obtain ⟨v,hv⟩ := hu
  rw [← inv_smul_smul₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hN) u, hv]
  exact ⟨(N : ℝ)⁻¹ • iv ℝ v, by ext; simp [iv]⟩

lemma finite_level_reps [Finite n] (hN : N ≠ 0) :
    ∃ S : Set (n → ℂ), S.Finite ∧ ∀ u : n → ℂ, Level N u →
      ∃ v ∈ S, Level N v ∧ ∃ w, u = v + iv ℂ w := by
  let f (x : n → Fin N) := (N : ℂ)⁻¹ • iv ℂ (fun i => ((x i).val : ℤ))
  have hc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hz : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  refine ⟨_, Set.finite_range f, ?_⟩
  rintro u ⟨a,ha⟩
  have hl (i) := Int.emod_nonneg (a i) hz
  let x (i) : Fin N := ⟨(a i % (N : ℤ)).toNat, by have := Int.emod_lt (a i) hz; omega⟩
  let w (i) := a i / (N : ℤ)
  have e : (N : ℂ) • f x = iv ℂ (fun i => ((x i).val : ℤ)) :=
    smul_inv_smul₀ hc _
  refine ⟨f x, ⟨x,rfl⟩, ⟨_, e⟩, w, smul_right_injective _ hc ?_⟩
  beta_reduce
  rw [ha, smul_add, e, ← Int.cast_natCast (R := ℂ), ← iv_zsmul, ← iv_add]
  congr 1
  ext i
  simp [x, w, max_eq_left (hl i), Int.emod_add_mul_ediv]

lemma clear_den [Finite n] (a : n → ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ 2 ∣ N ∧ ∀ i, ∃ v : ℤ, (N : ℚ) * a i = v := by
  cases nonempty_fintype n
  refine ⟨2 * ∏ i, (a i).den, ?_, dvd_mul_right .., ?_⟩
  · exact mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr fun i _ => (a i).den_pos.ne')
  intro i
  have hd := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  obtain ⟨b,hb⟩ := dvd_mul_of_dvd_right hd 2
  refine ⟨(a i).num * (b : ℤ), ?_⟩
  rw [hb, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

lemma exists_level [Finite n] (χ : n → TChar g) :
    ∃ N : ℕ, N ≠ 0 ∧ 2 ∣ N ∧ ∀ j, Level N (χ j).vec := by
  obtain ⟨N, hN, hd, h⟩ := clear_den (fun p : n × Idx g => Sum.elim (χ p.1).1 (χ p.1).2 p.2)
  choose v hv using h
  refine ⟨N, hN, hd, fun j => ⟨fun i => v (j,i), funext fun i => ?_⟩⟩
  simpa [TChar.vec, iv] using congrArg (Rat.cast : ℚ → ℂ) (hv (j,i))

/-- Finite family (for positive N). -/
def family (g N : ℕ) : Set (JacFn g) :=
  {F | ∃ u : Vect g, Level N u ∧ ∃ z : ℂ, z ^ (2 * N ^ 2) = 1 ∧
    F = fun τ w => z * thetaF u τ w}

lemma Level.family {u : Vect g} (hu : Level N u) : thetaF u ∈ family g N :=
  ⟨u, hu, 1, one_pow _, by simp⟩

lemma finite_family (g : ℕ) (hN : N ≠ 0) : (family g N).Finite := by
  obtain ⟨S,hs,hr⟩ := finite_level_reps (n := Idx g) hN
  have hz : {z : ℂ | z ^ (2 * N ^ 2) = 1}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero
      (show 0 < 2 * N ^ 2 by positivity) (1 : ℂ))).subset ?_
    intro z hz
    change z ^ _ = _ at hz
    simp [Polynomial.IsRoot, hz]
  apply (Set.Finite.image2 (fun u z τ w => z * thetaF u τ w) hs hz).subset
  rintro _ ⟨u, hu, z, hz, rfl⟩
  obtain ⟨v, hv, hl, a, rfl⟩ := hr u hu
  refine ⟨v, hv, z * expi (fstV v ⬝ᵥ (iv ℂ (sndV a) + iv ℂ (sndV a))), ?_, ?_⟩
  · rw [Set.mem_ofPred, mul_pow, hz, one_mul]
    exact hl.fst.dot_pow ((level_iv _).add (level_iv _))
  · funext τ w
    beta_reduce
    rw [thetaF_shift_int, mul_assoc]

variable {P Q : Gamma g}

/-- One transformation with scalar s, at level N. -/
def Transform (N : ℕ) (τ : Mat g) (P : Gamma g) (s : ℂ) : Prop :=
  ht (P.act τ) = ‖s‖ ^ 4 * ht τ ∧
  ∀ F ∈ family g N, ∃ F' ∈ family g N, ∀ w, F τ (P.mx ℂ *ᵥ w) = s * F' (P.act τ) w

def Good (τ : Mat g) (P : Gamma g) : Prop :=
  ∀ N, 2 ∣ N → ∃ s, Transform N τ P s

lemma Good.one (τ : Mat g) : Good τ 1 :=
  fun _ _ => ⟨1, by simp, fun F h => ⟨F,h,by simp⟩⟩

lemma Good.trans (hp : Good τ P) (hq : Good (P.act τ) Q) (h : IsSiegel τ) :
    Good τ (P * Q) := by
  intro N hN
  obtain ⟨s, hs, hp'⟩ := hp N hN
  obtain ⟨t, ht, hq'⟩ := hq N hN
  refine ⟨s * t, ?_, fun F hF => ?_⟩
  · rw [P.mul_act Q h, ht, hs, norm_mul]; ring
  obtain ⟨F', hF', he⟩ := hp' F hF
  obtain ⟨F'', hF'', he'⟩ := hq' F' hF'
  exact ⟨F'', hF'', fun w => by
    rw [P.mul_act Q h, P.mul_mx, ← mulVec_mulVec, he, he', mul_assoc]⟩

/-- Transforming theta of zero characteristic suffices, by the shift identity. -/
lemma transform_of_zero (h : IsSiegel τ) {s : ℂ} (hs : ht (P.act τ) = ‖s‖ ^ 4 * ht τ)
    {d : Vect g} (hd : Level N d)
    (he : ∀ w, thetaF 0 τ (P.mx ℂ *ᵥ w) = s * thetaF d (P.act τ) w) :
    Transform N τ P s := by
  refine ⟨hs, ?_⟩
  rintro _ ⟨u, hu, z, hz, rfl⟩
  let v := P⁻¹.mx ℂ *ᵥ u
  have hv : Level N v := hu.mx _
  have heq : P.mx ℂ *ᵥ v = u := by simp [v, mulVec_mulVec]
  let a := expi (fstV u ⬝ᵥ sndV u)
  let b := expi (fstV v ⬝ᵥ (sndV v + sndV d + sndV d))
  refine ⟨_, ⟨_, hd.add hv, z * a / b, ?_, rfl⟩, fun w => ?_⟩
  · rw [div_pow, mul_pow, hz, hu.fst.dot_pow hu.snd,
      hv.fst.dot_pow ((hv.snd.add hd.snd).add hd.snd), mul_one, div_one]
  · have hb : b ≠ 0 := Complex.exp_ne_zero _
    have h₁ := thetaF_shift h.1 0 (P.mx ℂ *ᵥ v) (P.mx ℂ *ᵥ w)
    rw [zero_add, sndV_zero, add_zero, add_zero, P.pair_mx, ← mulVec_add, he, heq] at h₁
    beta_reduce
    rw [h₁, thetaF_shift (P.siegel h).1]
    change z * (a * _ * _) = s * (_ * (b * _ * _))
    field_simp

lemma theta_zero (τ : Mat g) (b z) :
    θ 0 b τ z = ∑' n, θexp τ (z + b) (iv ℂ n) := by simp [θ, θterm]; rfl

/-! ## Levi -/

lemma Good.levi (h : IsSiegel τ) {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U) :
    Good τ (Gamma.levi hU) := by
  intro N _
  refine ⟨1, transform_of_zero h (by simp [Gamma.ht_levi]) Level.zero (fun w => ?_)⟩
  set P := Gamma.levi hU
  rw [one_mul]
  have hf : fstV (P.mx ℂ *ᵥ w) = ix ℂ U *ᵥ fstV w := by
    simp [P, Gamma.levi_mx, fromBlocks_mulVec]
  have hw : (ix ℂ U)ᵀ *ᵥ W τ *ᵥ (P.mx ℂ *ᵥ w) = W (P.act τ) *ᵥ w := by
    rw [mulVec_mulVec w, P.W_act h, ← mulVec_mulVec, mulVec_mulVec, Gamma.levi_denom_mul,
      one_mulVec]
  simp only [thetaF, thetaQuad, hf, pull_dot, hw, fstV_zero, sndV_zero, theta_zero, add_zero]
  let e := Equiv.ofBijective (mulVec U) ⟨mulVec_injective_of_isUnit hU,
    fun v => ⟨U⁻¹ *ᵥ v, by
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hU), one_mulVec]⟩⟩
  congr 1
  rw [← e.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [show e n = U *ᵥ n from rfl, iv_mulVec]
  unfold θexp
  rw [pull_dot, pull_dot, hw, Gamma.levi_act, ← mulVec_mulVec, ← mulVec_mulVec]

/-! ## Shift -/

variable {T : Matrix (Fin g) (Fin g) ℤ}

lemma even_dot_diag (hT : T.IsSymm) (v) : Even (v ⬝ᵥ T *ᵥ v - v ⬝ᵥ T.diag) := by
  rw [← Finset.univ_sum_single v]
  refine Finset.sum_induction _ (fun v => Even (v ⬝ᵥ T *ᵥ v - v ⬝ᵥ T.diag)) ?_ (by simp) ?_
  · rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y + a ⬝ᵥ T *ᵥ b, ?_⟩
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    rw [← quad_transpose T a b, hT.eq]
    omega
  · intro i _
    simp [single_dotProduct, mulVec_single, Int.even_sub, Int.even_mul]

lemma theta_shift_zero (hT : T.IsSymm) (τ : Mat g) (z) :
    θ 0 ((-1/2 : ℂ) • iv ℂ T.diag) (τ + ix ℂ T) z = θ 0 0 τ z := by
  rw [theta_zero, theta_zero, add_zero]
  refine tsum_congr fun v => ?_
  obtain ⟨k,hk⟩ := even_dot_diag hT v
  have he : expi ((v ⬝ᵥ T *ᵥ v - v ⬝ᵥ T.diag : ℤ) : ℂ) = 1 := by
    rw [hk, Int.cast_add, ← two_mul, expi_two_int]
  conv_rhs => rw [← mul_one (θexp ..), ← he]
  rw [Int.cast_sub, ← iv_dot, ← iv_dot, iv_mulVec]
  unfold θexp expi
  rw [← Complex.exp_add, add_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1; ring

lemma Good.shift (h : IsSiegel τ) (hT : T.IsSymm) : Good τ (Gamma.shift hT) := by
  rintro _ ⟨N, rfl⟩
  have hl : Level (2*N) (Sum.elim (0 : Fin g → ℂ) ((-1/2 : ℂ) • iv ℂ T.diag)) := by
    refine ⟨Sum.elim 0 ((-(N : ℤ)) • T.diag), ?_⟩
    funext i
    cases i <;> simp [iv]
    ring
  refine ⟨1, transform_of_zero h (by simp [Gamma.ht_shift]) hl (fun w => ?_)⟩
  have hf : fstV (shear (ix ℂ T) *ᵥ w) = fstV w := by simp [shear, fromBlocks_mulVec]
  simp [thetaF, thetaQuad, Gamma.shift_mx, hf, mulVec_mulVec, W_shear, Gamma.shift_act,
    theta_shift_zero hT]

end OAI.NumberTheory.Transcendence.Exponential.Siegel
