module

public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Spectrum
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Pattern

/-!
# Fourth moments of sums over sites

Elementary induction for a centered scalar observable on a finite space.
Written for the analytic matrix action construction (diagonal gates become sums
of independent copies at site scale).

Construct a MatrixIso for every sitewise gate, with determinant centered
(logarithmic absolute value centered to mean zero) and controlled by
the classical site labels. Other than diagonal dials the unitary factors
are inexpensive; the dials are admissible by the replication moments.
Their fourth moments are recorded for the match proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction.Replicas

open scoped BigOperators
open Finset

variable {X : Type*} [Fintype X] [Nonempty X]

def sum (f : X → ℝ) {n : ℕ} (x : Fin n → X) : ℝ := ∑ i, f (x i)

omit [Nonempty X] in
lemma step (f : X → ℝ) (n : ℕ) (p : ℝ → ℝ) :
    (𝔼 x : Fin (n+1) → X, p (sum f x)) =
      𝔼 i, 𝔼 x : Fin n → X, p (f i + sum f x) := by
  rw [← expect_product', univ_product_univ]
  symm
  exact Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => X)) _ _ (by
    rintro ⟨i,x⟩
    simp [sum, Fin.sum_univ_succ])

lemma mean (n : ℕ) (f : X → ℝ) :
    (𝔼 x : Fin n → X, sum f x) = n * 𝔼 i, f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t)]
    simp [expect_add_distrib, ih]; ring

variable {f : X → ℝ} (hf : 𝔼 i, f i = 0)
include hf

lemma second (n : ℕ) :
    (𝔼 x : Fin n → X, (sum f x)^2) = n * 𝔼 i, (f i)^2 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t^2)]
    simp [add_sq, expect_add_distrib, ← mul_expect, mean, hf, ih]; ring

lemma fourth (n : ℕ) :
    (𝔼 x : Fin n → X, (sum f x)^4) =
      n * (𝔼 i, (f i)^4) + 3 * n * (n - 1 : ℝ) * (𝔼 i, (f i)^2)^2 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t^4)]
    have poly (x y : ℝ) :
        (x+y)^4 = x^4 + 4*x^3*y + 6*x^2*y^2 + 4*x*y^3 + y^4 := by ring
    simp [poly, expect_add_distrib, ← mul_expect, ← expect_mul, mean, hf, ih, second hf]
    ring

end MatrixAction.Replicas

namespace Pattern

open Presentation Circuit Filter Alphabet Finset
open scoped BigOperators Topology

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q]

def boxAvg [Finite X] (d : X → ℝ) : ℝ :=
  letI := Fintype.ofFinite X
  𝔼 a, d a

omit [Alphabet X] in
lemma boxAvg_eq [Fintype X] (d : X → ℝ) :
    boxAvg d = 𝔼 a, d a := by
  rename_i i
  unfold boxAvg
  rw [Subsingleton.elim (Fintype.ofFinite X) i]

abbrev screenReg (X Q : Type) [Alphabet X] [Alphabet Q] :=
  P.block X ◇ P.block Q

def siteHeart (d : X → Q → ℝ) : X × Q → ℝ :=
  fun p => d p.1 p.2 - boxAvg (fun x => 𝔼 q, d x q)

omit [Alphabet Q] in
lemma siteHeart_mean [Fintype X] [Nonempty Q] (d : X → Q → ℝ) :
    𝔼 p, siteHeart d p = 0 := by
  rw [← univ_product_univ, expect_product]
  simp [siteHeart, boxAvg_eq, expect_sub_distrib]

def gateScore (d : X → Q → ℝ) (i : ι) (p : P.screenReg X Q i) : ℝ :=
  w.temp i * MatrixAction.Replicas.sum (siteHeart d) (P.zipEquiv X Q i p)

lemma gateScore_probe [Fintype X] (d : X → Q → ℝ) (i : ι) (r : ℝ → ℝ) :
    (𝔼 p, r (P.gateScore d i p)) =
      𝔼 x : P.Sites i → X × Q, r (w.temp i * MatrixAction.Replicas.sum (siteHeart d) x) := by
  exact Fintype.expect_equiv (show P.screenReg X Q i ≃ (P.Sites i → X × Q) from
    P.zipEquiv X Q i) _ _ (fun _ => rfl)

lemma gateScore_mean (d : X → Q → ℝ) (i : ι) : 𝔼 p, P.gateScore d i p = 0 := by
  let := Fintype.ofFinite X
  rw [gateScore_probe P d i (fun x => x), ← mul_expect, MatrixAction.Replicas.mean,
    siteHeart_mean, mul_zero, mul_zero]

lemma gateScore_second [Fintype X] (te : w.temp = w.eps) (d : X → Q → ℝ) :
    Tendsto (fun i => 𝔼 p, P.gateScore d i p ^ 2) w.U
      (𝓝 (2 / (P.k^2 * Real.log P.k) * 𝔼 p, siteHeart d p ^ 2)) := by
  refine (P.law.mul_const _).congr fun i => ?_
  rw [gateScore_probe P d i (fun x => x^2)]
  simp only [mul_pow, ← mul_expect]
  rw [MatrixAction.Replicas.second (siteHeart_mean d), te, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

def rateFactor (P : Pattern w) := 2 / (P.k^2 * Real.log P.k)

lemma gateScore_fourth [Fintype X] (te : w.temp = w.eps) (d : X → Q → ℝ) :
    Tendsto (fun i => 𝔼 p, P.gateScore d i p ^ 4) w.U
      (𝓝 (3 * (P.rateFactor * 𝔼 p, siteHeart d p ^ 2)^2)) := by
  let m₂ := 𝔼 p, siteHeart d p ^ 2
  let m₄ := 𝔼 p, siteHeart d p ^ 4
  have h := ((((P.law.mul (w.eps_lim.pow 2)).mul_const (m₄ - 3*m₂^2))).add
    (((P.law.mul_const m₂).pow 2).const_mul 3))
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at h
  refine h.congr fun i => ?_
  rw [gateScore_probe P d i (fun x => x^4)]
  simp only [mul_pow, ← mul_expect]
  rw [MatrixAction.Replicas.fourth (siteHeart_mean d), te, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [m₂,m₄]
  ring

lemma gateScore_admissible (te : w.temp = w.eps) (d : X → Q → ℝ) :
    MatrixIso.Admissible w.U (P.screenReg X Q).toFrame (P.gateScore d) where
  center := tendsto_const_nhds.congr (fun i => (P.gateScore_mean d i).symm)
  bdd := by
    let := Fintype.ofFinite X
    exact ⟨_, ((P.gateScore_second te d).eventually
      (ge_mem_nhds (lt_add_one _)))⟩

lemma gateScore_fourth_bdd (te : w.temp = w.eps) (d : X → Q → ℝ) :
    ∃ C, ∀ᶠ i in w.U, 𝔼 p, P.gateScore d i p ^ 4 ≤ C := by
  let := Fintype.ofFinite X
  exact ⟨_, (P.gateScore_fourth te d).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma drift_eq [Fintype X] (d : X → Q → ℝ) :
    (2 / (P.k^2 * Real.log P.k) * 𝔼 p, siteHeart d p ^ 2) * Real.log P.k =
      MatrixAction.driftSq P.k d := by
  rw [mul_right_comm, ← univ_product_univ, expect_product]
  have : 2 / (P.k^2 * Real.log P.k) * Real.log P.k = 2 / P.k^2 := by
    field_simp [P.log_pos.ne', P.pos.ne']
  rw [this, MatrixAction.driftSq]
  congr 1
  simp [siteHeart, sub_sq, boxAvg_eq, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, ← expect_mul]
  ring

end Pattern

/-! ## Recentering the site matrices -/

namespace ComplexGL

open Pattern Finset
open scoped BigOperators Matrix Kronecker

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]

def drone (g : ComplexGL Q) : ℝ := Real.log ‖g.val.det‖ / Fintype.card Q

lemma det_ne (g : ComplexGL Q) : g.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse g.inv_val

lemma drone_mul (g h : ComplexGL Q) : drone (g*h) = drone g + drone h := by
  unfold drone
  rw [Units.val_mul, Matrix.det_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (det_ne g)) (norm_ne_zero_iff.mpr (det_ne h)),
    add_div]

lemma drone_single {g : ComplexGL Q} (h : g.val.det = 1) : drone g = 0 := by simp [drone, h]

lemma drone_uni {g : ComplexGL Q} (h : Uni g) : drone g = 0 := by
  have e : g.val * g.valᴴ = 1 := h.2
  have d := congrArg (fun m => ‖Matrix.det m‖) e
  simp only [Matrix.det_mul, norm_mul, Matrix.det_conjTranspose, norm_star,
    Matrix.det_one, norm_one] at d
  have : ‖g.val.det‖ = 1 := by nlinarith [norm_nonneg g.val.det]
  simp [drone,this]

lemma drone_wire (e : Q ≃ R) (g : ComplexGL Q) : drone (wire e g) = drone g := by
  have h : (wire e g).val.det = g.val.det := Matrix.det_reindex_self e g.val
  simp only [drone,h,Fintype.card_congr e]

lemma drone_kron [Nonempty Q] [Nonempty R] (g : ComplexGL Q) (h : ComplexGL R) :
    drone (g.kronecker h) = drone g + drone h := by
  unfold drone
  have e := Matrix.det_kronecker g.val h.val
  change (g.kronecker h).val.det = _ at e
  rw [e,norm_mul, norm_pow, norm_pow, Real.log_mul
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (det_ne g)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (det_ne h))),
    Real.log_pow, Real.log_pow, Fintype.card_prod, Nat.cast_mul]
  field_simp

lemma drone_wave (d : Q → ℂ) : drone (wave d) = 𝔼 i, (d i).re := by
  simp [drone,Matrix.det_diagonal,← Complex.exp_sum,Complex.norm_exp,
    Complex.re_sum, expect_eq_sum_div_card]

variable {X Y : Type} [Finite X] [Finite Y]

/-- Recentered single-site matrix. -/
def bleach (g : X → ComplexGL Q) (x : X) : Matrix Q Q ℂ :=
  Complex.exp (-(boxAvg (drone ∘ g) : ℝ)) • (g x).val

lemma bleach_mul (g h : X → ComplexGL Q) (x : X) :
    bleach (g*h) x = bleach g x * bleach h x := by
  let := Fintype.ofFinite X
  simp only [bleach,boxAvg_eq,Pi.mul_apply,Function.comp_apply,drone_mul,
    expect_add_distrib,Units.val_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.exp_add]
  simp

lemma bleach_same (g : X → ComplexGL Q) (h : ∀ x, drone (g x) = 0) (x : X) :
    bleach g x = (g x).val := by simp [bleach,boxAvg,h]

lemma bleach_single (g : X → ComplexGL Q) (h : ∀ x, (g x).val.det = 1) (x : X) :
    bleach g x = (g x).val := bleach_same g (fun a => drone_single (h a)) x

lemma bleach_uni (g : X → ComplexGL Q) (h : ∀ x, Uni (g x)) (x : X) :
    bleach g x = (g x).val := bleach_same g (fun a => drone_uni (h a)) x

lemma bleach_one (x : X) : bleach (Q := Q) 1 x = 1 := bleach_uni (Q := Q) 1 (fun _ => Uni.one) x

lemma bleach_comp (e : X ≃ Y) (g : Y → ComplexGL Q) (x : X) :
    bleach (g ∘ e) x = bleach g (e x) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [bleach,boxAvg_eq,Function.comp_apply]
  rw [Fintype.expect_equiv e _ (fun y => drone (g y)) (fun _ => rfl)]

lemma bleach_spectator [Nonempty Y] (g : X → ComplexGL Q) (p : X × Y) :
    bleach (fun z : X × Y => g z.1) p = bleach g p.1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [bleach,boxAvg_eq,← univ_product_univ,expect_product,Function.comp_apply]
  simp

lemma bleach_spectator' [Nonempty X] (g : Y → ComplexGL Q) (p : X × Y) :
    bleach (fun z : X × Y => g z.2) p = bleach g p.2 :=
  (bleach_comp (Equiv.prodComm ..) (fun z => g z.1) p).trans (bleach_spectator ..)

lemma bleach_wire (e : Q ≃ R) (g : X → ComplexGL Q) (x : X) (a b : Q) :
    bleach (fun z => wire e (g z)) x (e a) (e b) = bleach g x a b := by
  simp [bleach,boxAvg,drone_wire]

lemma bleach_kron [Nonempty Q] [Nonempty R] (g : X → ComplexGL Q) (h : X → ComplexGL R) (x : X) :
    bleach (fun z => (g z).kronecker (h z)) x = bleach g x ⊗ₖ bleach h x := by
  let := Fintype.ofFinite X
  ext i j
  simp [bleach,boxAvg_eq,drone_kron,expect_add_distrib,kron_apply,
    Complex.exp_add]
  ring

end ComplexGL

/-! ## Site-controlled gate matrices -/

namespace Pattern

open Presentation Circuit ComplexGL Alphabet MatrixApprox Matrix
open scoped Kronecker

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

def screenFlip (X Q : Type) [Alphabet X] [Alphabet Q] (i : ι) :
    P.screenReg X Q i ≃ (P.Sites i → Q) × P.block X i :=
  Equiv.prodComm ..

def gateMatrix (g : X → ComplexGL Q) (i : ι) :
    Matrix (P.screenReg X Q i) (P.screenReg X Q i) ℂ :=
  (blockDiagonal fun x : P.block X i =>
    piKronecker fun j => bleach g (x j)).submatrix (P.screenFlip ..) (P.screenFlip ..)

lemma gateMatrix_apply (g : X → ComplexGL Q) (i : ι) (p q : P.screenReg X Q i) :
    P.gateMatrix g i p q =
      if p.1 = q.1 then ∏ j, bleach g (p.1 j) (p.2 j) (q.2 j) else 0 := by
  rw [gateMatrix, submatrix_apply, blockDiagonal_apply]
  rfl

lemma gateMatrix_one (i : ι) :
    P.gateMatrix (1 : X → ComplexGL Q) i = 1 := by
  simp only [gateMatrix, bleach_one, piKronecker_one]
  have h : (fun _ : P.block X i => (1 : Matrix (P.Sites i → Q) (P.Sites i → Q) ℂ)) = 1 := rfl
  rw [h, blockDiagonal_one, submatrix_one_equiv]

lemma gateMatrix_mul (g h : X → ComplexGL Q) (i : ι) :
    P.gateMatrix (g*h) i = P.gateMatrix g i * P.gateMatrix h i := by
  simp only [gateMatrix, bleach_mul, piKronecker_mul]
  rw [blockDiagonal_mul, submatrix_mul_equiv]

lemma gateMatrix_uni (g : X → ComplexGL Q) (h : ∀ x, Uni (g x)) (i : ι) :
    P.gateMatrix g i ∈ unitaryGroup _ ℂ := by
  have inv : (P.gateMatrix g i)ᴴ = P.gateMatrix g⁻¹ i := by
    ext p q
    rw [conjTranspose_apply, gateMatrix_apply, gateMatrix_apply]
    by_cases e : p.1 = q.1
    · rw [ite_eq_left e.symm, ite_eq_left e, e, star_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [bleach_uni g h, bleach_uni g⁻¹ (fun x => (h x).inv), Pi.inv_apply,
        uni_iff.mp (h _), conjTranspose_apply]
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e, star_zero]
  constructor <;>
    rw [Matrix.star_eq_conjTranspose, inv, ← gateMatrix_mul] <;> simp [gateMatrix_one]

lemma gateMatrix_dial (d : X → Q → ℝ) :
    P.gateMatrix (fun x => wave (fun i => d x i)) =
      MatrixIso.expDiag w.temp (P.screenReg X Q).toFrame (P.gateScore d) := by
  funext i
  ext p q
  rw [gateMatrix_apply, MatrixIso.expDiag, diagonal_apply]
  by_cases hx : p.1 = q.1
  · rw [ite_eq_left hx]
    by_cases he : p=q
    · subst q
      rw [ite_eq_left rfl, gateScore, mul_div_cancel_left₀ _ (w.temp_pos i).ne']
      unfold MatrixAction.Replicas.sum
      rw [Real.exp_sum, Complex.ofReal_prod]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [bleach, wave_val, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, ← Complex.exp_add]
      simp [siteHeart,drone_wave, Function.comp_def]
      congr 1
      ring
    · rw [ite_eq_right he]
      obtain ⟨j,hj⟩ : ∃ j, p.2 j ≠ q.2 j := by
        by_contra! h
        exact he (Prod.ext hx (funext h))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bleach,hj])
  · rw [ite_eq_right hx, ite_eq_right (show p ≠ q from fun h => hx (congrArg Prod.fst h))]

open scoped Matrix.Norms.L2Operator

def unitaryIso (A : ThermalReg w) (M : Mats A.toFrame A.toFrame) (h : ∀ i, M i ∈ unitaryGroup _ ℂ) :
    MatrixIso A A where
  mat := M
  back i := (M i)ᴴ
  ok := by
    have hh (i) : ‖M i‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (h i)).le
    have ht (i) := (w.temp_pos i).le
    exact .tight (fun i => (h i).2) (fun i => (h i).1)
      (.of_norm_le ht (.of_forall hh))
      (.of_norm_le ht (.of_forall fun i => (norm_star (M i)).le.trans (hh i)))

lemma exists_gateIso (te : w.temp = w.eps) (g : X → ComplexGL Q) :
    ∃ d : P.screenReg X Q ⇝ P.screenReg X Q, d.mat = P.gateMatrix g := by
  let u x := stageLeft (g x)
  let v x := stageRight (g x)
  let r x := pitch (g x)
  let A := P.screenReg X Q
  let U := unitaryIso A _ (P.gateMatrix_uni u (fun x => uni_stageLeft _))
  let V := unitaryIso A _ (P.gateMatrix_uni v (fun x => uni_stageRight _))
  let D := MatrixIso.dial A (P.gateScore_admissible te r)
  use V ⨟ (D ⨟ U)
  have he : g = u * (fun x => wave (fun i => r x i)) * v :=
    funext fun x => svd _
  conv_rhs => rw [he]
  funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, gateMatrix_mul, gateMatrix_mul, gateMatrix_dial]
  rfl

def gateIso (te : w.temp = w.eps) (g : X → ComplexGL Q) :
    P.screenReg X Q ⇝ P.screenReg X Q :=
  (exists_gateIso P te g).choose

variable (te : w.temp = w.eps)

lemma gateIso_mat (g : X → ComplexGL Q) :
    (P.gateIso te g).mat = P.gateMatrix g :=
  (exists_gateIso P te g).choose_spec

lemma gateIso_one :
    P.gateIso te (1 : X → ComplexGL Q) = idG := by
  apply MatrixIso.ext
  funext i
  rw [gateIso_mat, gateMatrix_one, MatrixIso.mat_idG]

lemma gateIso_mul (g h : X → ComplexGL Q) :
    P.gateIso te (g * h) = P.gateIso te h ⨟ P.gateIso te g := by
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, gateIso_mat, gateIso_mat, gateIso_mat, gateMatrix_mul]

lemma gateIso_dial (d : X → Q → ℝ) :
    P.gateIso te (fun x => wave (fun i => d x i)) =
      MatrixIso.dial (P.screenReg X Q) (P.gateScore_admissible te d) := by
  apply MatrixIso.ext
  rw [gateIso_mat, gateMatrix_dial, MatrixIso.mat_dial]

end Pattern

end OAI.NumberTheory.Transcendence.Schanuel
