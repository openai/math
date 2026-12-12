module

public import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
public import OAI.NumberTheory.Transcendence.Deep.PBC.Band
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import OAI.NumberTheory.Transcendence.Deep.Et.Hensel

/-!
# Laurent factorization over a henselian ring

Key algebra for proper base change. The two charts over the projective
line are absolutely integrally closed; the overlap is a domain integral
over Laurent polynomials. We study the special fiber, i.e. both charts and
overlap reduced modulo the maximal ideal of the henselian base.

* The Laurent factorization trick (`solve`). In a suitable window, a
  factorization equation with error is governed by a finite polynomial
  system on the base, so Hensel applies.
* Specialize the equation to the Kummer–Artin–Schreier polynomial, and use
  absolute integral closedness. Obtain the special-fiber Mayer–Vietoris
  decomposition of locally constant mod-p functions.
* Also package the lifting of matching idempotents.

No Noetherian or characteristic restrictions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PBC.Laurent

open IsLocalRing Submodule

/-! ## Polynomial errors with values in modules -/
section
open MvPolynomial

variable {R ι D : Type*} [CommRing R] [CommRing D] [Algebra R D]

/-- Polynomial functions valued in D, with coefficients controlled by an
R-submodule and shape controlled by an ideal of polynomials. -/
def forms (J : Ideal (MvPolynomial ι R)) (W : Submodule R D) :
    Submodule R ((ι → R) → D) :=
  span R {f | ∃ p ∈ J, ∃ x ∈ W, f = fun r => p.eval r • x}

variable {J J' : Ideal (MvPolynomial ι R)} {W W' : Submodule R D} {x : D}

theorem form {p : MvPolynomial ι R} (hp : p ∈ J) (hx : x ∈ W) :
    (fun r => p.eval r • x) ∈ forms J W :=
  subset_span ⟨_, hp, _, hx, rfl⟩

theorem forms_mono (hj : J ≤ J') (hw : W ≤ W') :
    forms J W ≤ forms J' W' := by
  refine span_le.mpr ?_
  rintro _ ⟨p, hp, x, hx, rfl⟩
  exact form (hj hp) (hw hx)

theorem forms_mul :
    forms J W * forms J' W' ≤ forms (J * J') (W * W') := by
  rw [forms, forms, span_mul_span, span_le]
  rintro _ ⟨_, ⟨p, hp, x, hx, rfl⟩, _, ⟨q, hq, y, hy, rfl⟩, rfl⟩
  rw [SetLike.mem_coe]
  convert form (Ideal.mul_mem_mul hp hq) (mul_mem_mul hx hy) using 1
  ext r
  simp only [Pi.mul_apply, map_mul, smul_mul_smul_comm]

theorem form_mul {f g : (ι → R) → D} (hf : f ∈ forms J W) (hg : g ∈ forms J' W') :
    f * g ∈ forms (J * J') (W * W') :=
  forms_mul (mul_mem_mul hf hg)

theorem form_const (hx : x ∈ W) :
    (fun _ : ι → R => x) ∈ forms ⊤ W := by
  simpa using form (show (1 : MvPolynomial ι R) ∈ (⊤ : Ideal _) from trivial) hx

theorem form_pow {f : (ι → R) → D} (hf : f ∈ forms J W) (n : ℕ) :
    f ^ n ∈ forms (J ^ n) (W ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, Ideal.one_eq_top, Pi.one_def]
    exact form_const (one_le.mp le_rfl)
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact form_mul ih hf

theorem expand [Fintype ι] {v : ι → D} {f : (ι → R) → D}
    (hf : f ∈ forms J (span R (Set.range v))) :
    ∃ q : ι → MvPolynomial ι R, (∀ i, q i ∈ J) ∧
      ∀ r, f r = ∑ i, (q i).eval r • v i := by
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨p, hp, x, hx, rfl⟩ := hf
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun R).mp hx
    exact ⟨fun i => p * C (c i), fun _ => Ideal.mul_mem_right _ _ hp,
      fun r => by simp [Finset.smul_sum, smul_smul]⟩
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨p, hp, e⟩ := h
    obtain ⟨q, hq, e'⟩ := h'
    exact ⟨fun i => p i + q i, fun i => add_mem (hp i) (hq i),
      by simp [e, e', add_smul, Finset.sum_add_distrib]⟩
  | smul c _ _ h =>
    obtain ⟨p, hp, e⟩ := h
    exact ⟨fun i => C c * p i, fun i => Ideal.mul_mem_left _ _ (hp i),
      by simp [e, Finset.smul_sum, smul_smul]⟩

def vanishing (ι R : Type*) [CommRing R] : Ideal (MvPolynomial ι R) :=
  RingHom.ker (eval 0)

variable [HenselianLocalRing R]

/-- Polynomials vanishing with first derivatives mod m. -/
def error (ι R : Type*) [CommRing R] [HenselianLocalRing R] : Ideal (MvPolynomial ι R) where
  carrier := {p | residue R (p.eval 0) = 0 ∧ ∀ i, residue R ((pderiv i p).eval 0) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    exact ⟨by rw [map_add, map_add, hp, hq, add_zero],
      fun i => by rw [map_add, map_add, map_add, hp', hq', add_zero]⟩
  smul_mem' := by
    rintro p q ⟨hq, hq'⟩
    rw [smul_eq_mul]
    exact ⟨by rw [map_mul, map_mul, hq, mul_zero],
      fun i => by
        simp only [pderiv_mul, map_add, map_mul, hq, hq', mul_zero, add_zero]⟩

theorem vanishing_sq : vanishing ι R * vanishing ι R ≤ error ι R := by
  refine Ideal.mul_le.mpr ?_
  intro p hp q hq
  change p.eval 0 = 0 at hp
  change q.eval 0 = 0 at hq
  exact ⟨by rw [map_mul, hp, zero_mul, map_zero],
    fun i => by simp only [pderiv_mul, map_add, map_mul, hp, hq, zero_mul, mul_zero,
      map_zero, add_zero]⟩

theorem small_form (hx : x ∈ maximalIdeal R • W) :
    (fun _ => x) ∈ forms (error ι R) W := by
  refine smul_induction_on hx ?_ (fun _ _ ha hb => add_mem ha hb)
  intro c hc a ha
  have hp : C c ∈ error ι R := by
    constructor <;> simp [residue_eq_zero_iff, hc]
  simpa using form hp ha

variable [Fintype ι]

theorem fixed_point {q : ι → MvPolynomial ι R} (hq : ∀ i, q i ∈ error ι R) :
    ∃ r : ι → R, (∀ i, (q i).eval r = r i) ∧ ∀ i, r i ∈ maximalIdeal R := by
  classical
  let F i := X i - q i
  have e0 i : residue R ((F i).eval 0) = 0 := by
    unfold F
    rw [map_sub, map_sub, (hq i).1, eval_X, Pi.zero_apply, map_zero, sub_zero]
  let M := Matrix.of fun i j => (pderiv j (F i)).eval 0
  have em : M.map (residue R) = 1 := by
    ext i j
    unfold M
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    unfold F
    rw [map_sub, map_sub, map_sub, (hq i).2, sub_zero, pderiv_X]
    by_cases h : i = j <;> simp [h]
  have hu : IsUnit M.det := by
    apply IsUnit.of_map (residue R)
    rw [RingHom.map_det]
    change IsUnit (M.map (residue R)).det
    rw [em, Matrix.det_one]
    exact isUnit_one
  obtain ⟨r, hr, hr'⟩ := Hensel.exists_mv_root F 0
    (fun i => (residue_eq_zero_iff _).mp (e0 i)) hu
  simp only [F, map_sub, eval_X, sub_eq_zero] at hr
  exact ⟨r, fun i => (hr i).symm, by simpa using hr'⟩

def lin (v : ι → D) (r : ι → R) : D := ∑ i, r i • v i

omit [HenselianLocalRing R] in
theorem lin_form {v : ι → D} (hv : ∀ i, v i ∈ W) :
    lin v ∈ forms (vanishing ι R) W := by
  rw [show lin v = ∑ i, fun r : ι → R => (X i).eval r • v i by ext; simp [lin]]
  exact sum_mem fun i _ => form (RingHom.mem_ker.mpr (by simp)) (hv i)

theorem lin_small {v : ι → D} (hv : ∀ i, v i ∈ W) {r : ι → R}
    (hr : ∀ i, r i ∈ maximalIdeal R) :
    lin v r ∈ maximalIdeal R • W :=
  sum_mem fun i _ => smul_mem_smul (hr i) (hv i)

/-- A linear combination of generators plus a polynomial perturbation
can be set to zero. -/
theorem lin_perturb {v : ι → D} (hw : span R (Set.range v) = W)
    {f : (ι → R) → D} (hf : f ∈ forms (error ι R) W) :
    ∃ r, (∀ i, r i ∈ maximalIdeal R) ∧ f r = lin v r := by
  subst W
  obtain ⟨q, hq, e⟩ := expand hf
  obtain ⟨r, hr, hr'⟩ := fixed_point hq
  exact ⟨r, hr', by simp [e, hr, lin]⟩

end

section
open Polynomial
variable {R ι D : Type*} [CommRing R] [HenselianLocalRing R]
  [CommRing D] [Algebra R D]
  {W Y Z M : Submodule R D}

/-- Substituting a form valued in the middle band. -/
theorem eval_form (h1 : 1 ≤ M) {q : D[X]} (hq : ∀ i, q.coeff i ∈ M)
    (hsmall : ∀ i < 2, q.coeff i ∈ maximalIdeal R • M)
    (hw : M ^ (q.natDegree + 1) ≤ W)
    {f} (hf : f ∈ forms (vanishing ι R) M) :
    (fun r => q.eval (f r)) ∈ forms (error ι R) W := by
  rw [show (fun r => q.eval (f r)) = ∑ i ∈ Finset.range (q.natDegree + 1),
      (fun _ => q.coeff i) * f ^ i by ext; simp [eval_eq_sum_range]]
  apply sum_mem
  intro i hi
  have hm : M * M ^ i ≤ W := by
    rw [← pow_succ']
    exact (pow_le_pow_right' h1 (Finset.mem_range.mp hi)).trans hw
  rcases lt_or_ge i 2 with h|h
  · have he : error ι R * vanishing ι R ^ i ≤ error ι R := Ideal.mul_le_left
    exact forms_mono he hm (form_mul (small_form (hsmall i h)) (form_pow hf i))
  · have hj : vanishing ι R ^ i ≤ error ι R :=
      (Ideal.pow_le_pow_right h).trans (by rw [pow_two]; exact vanishing_sq)
    have he : ⊤ * vanishing ι R ^ i ≤ error ι R := Ideal.mul_le_right.trans hj
    exact forms_mono he hm (form_mul (form_const (hq i)) (form_pow hf i))

theorem cross_form {L : D} (hL : L ∈ M) (hw : Y * Z * M ≤ W)
    {f g} (hf : f ∈ forms (vanishing ι R) Y) (hg : g ∈ forms (vanishing ι R) Z) :
    f * g * (fun _ => L) ∈ forms (error ι R) W :=
  have he : (vanishing ι R * vanishing ι R) * ⊤ ≤ error ι R :=
    Ideal.mul_le_left.trans vanishing_sq
  forms_mono he hw (form_mul (form_mul hf hg) (form_const hL))

theorem window_solve (h1 : 1 ≤ M) {U : Submodule R D}
    {q : D[X]} (hq : ∀ i, q.coeff i ∈ M)
    (hsmall : ∀ i < 2, q.coeff i ∈ maximalIdeal R • M)
    (hw : (Y ⊔ Z ⊔ M).FG)
    (hw₁ : M ^ (q.natDegree + 1) ≤ Y ⊔ Z ⊔ M)
    (hw₂ : Y * Z * U ≤ Y ⊔ Z ⊔ M) {L : D} (hL : L ∈ U) :
    ∃ a ∈ maximalIdeal R • Y, ∃ b ∈ maximalIdeal R • Z,
    ∃ c ∈ maximalIdeal R • M, q.eval c = a + b + c + a * b * L := by
  obtain ⟨s, hs⟩ := hw
  have (i : s) : ∃ a b c, a ∈ Y ∧ b ∈ Z ∧ c ∈ M ∧ a + b + c = i := by
    obtain ⟨d, hd, c, hc, e⟩ := mem_sup.mp (hs ▸ subset_span i.property)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hd
    exact ⟨a, b, c, ha, hb, hc, e⟩
  choose a b c ha hb hc e using this
  have hs' : span R (Set.range (fun i => a i + b i + c i)) = Y ⊔ Z ⊔ M := by
    simpa [e] using hs
  obtain ⟨r, hr, hr'⟩ := lin_perturb hs' (sub_mem
    (eval_form h1 hq hsmall hw₁ (lin_form hc))
    (cross_form hL hw₂ (lin_form ha) (lin_form hb)))
  refine ⟨_, lin_small ha hr, _, lin_small hb hr, _, lin_small hc hr, sub_eq_iff_eq_add.mp ?_⟩
  simpa [lin, smul_add, Finset.sum_add_distrib] using hr'

end

@[expose] public section

open Polynomial

variable {R D : Type*} [CommRing R] [HenselianLocalRing R] [CommRing D] [Algebra R D]

variable (R D)

/-- Reduction ideal. -/
def ideal : Ideal D := (maximalIdeal R).map (algebraMap R D)

variable {R D}

theorem mem_ideal {x : D} :
    x ∈ ideal R D ↔ x ∈ maximalIdeal R • (⊤ : Submodule R D) := by
  rw [Ideal.smul_top_eq_map]
  rfl

/-- The Laurent factorization trick. Two factors (one in either chart) and
one correcting variable in D, with prescribed reduction all zero. -/
theorem solve {A B : Submodule R D} {t : Dˣ} (h : Tails t A B)
    (hint : ∀ x : D, IsIntegral (base R t) x) (L : D)
    {q : D[X]} (h0 : q.coeff 0 ∈ ideal R D) (h1 : q.coeff 1 ∈ ideal R D) :
    ∃ a ∈ maximalIdeal R • A, ∃ b ∈ maximalIdeal R • B,
    ∃ c ∈ ideal R D, q.eval c = a + b + c + a * b * L := by
  -- Gather coefficients, retaining the congruences.
  obtain ⟨U, hu, hus, hu₀, hu₁⟩ := gather ((q.finite_range_coeff.insert L).insert 1)
    (mem_ideal.mp h0) (mem_ideal.mp h1)
  have hone : 1 ≤ U := one_le.mpr (hus (Or.inl rfl))
  -- Choose a window in which the products make sense.
  obtain ⟨M, Y, Z, hum, hy, hz, hw, hw₁, hw₂⟩ :=
    window h hint hu hone (q.natDegree + 1)
  have hsmall : ∀ i < 2, q.coeff i ∈ maximalIdeal R • M := by
    intro i hi
    apply smul_mono le_rfl hum
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption
  -- Apply Hensel with these finite data.
  obtain ⟨a, ha, b, hb, c, hc, e⟩ :=
    window_solve (hone.trans hum)
      (fun i => hum (hus (Or.inr (Or.inr ⟨i, rfl⟩))))
      hsmall hw hw₁ hw₂ (hus (Or.inr (Or.inl rfl)))
  exact ⟨a, smul_mono le_rfl hy ha, b, smul_mono le_rfl hz hb,
    c, mem_ideal.mpr (smul_mono le_rfl le_top hc), e⟩

variable {p : ℕ} [Fact p.Prime]
open Kummer

theorem solve_kummer {A B : Submodule R D} {t : Dˣ} (h : Tails t A B)
    (hint : ∀ x : D, IsIntegral (base R t) x)
    (K : Kummer p D) {d : D} (hd : K.P d ∈ ideal R D) :
    ∃ a ∈ maximalIdeal R • A, ∃ b ∈ maximalIdeal R • B, ∃ w ∈ ideal R D,
      K.P (K.op d w) = a + (1 + K.L ^ p * a) * b := by
  obtain ⟨s, hs⟩ := (K.isUnit_coeff_one.dvd : _ ∣ (-1 : D))
  let q := C (K.P d) + C (K.dir d ^ p) * K.poly.comp (C s * X) + X
  have evalq z : q.eval z = K.P (K.op d (s * z)) + z := by
    rw [P_op]
    simp [q, P]
  have h0 : q.coeff 0 ∈ ideal R D := by simpa [coeff_zero_eq_eval_zero, evalq]
  have h1 : q.coeff 1 ∈ ideal R D := by
    have : q.coeff 1 = - (K.L ^ p * K.P d) := by
      unfold q
      rw [coeff_add, coeff_add, coeff_C_mul, comp_C_mul_X_coeff, pow_one, ← hs, dir_pow]
      simp
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ hd)
  obtain ⟨a, ha, b, hb, c, hc, e⟩ := solve h hint (K.L ^ p) h0 h1
  refine ⟨a, ha, b, hb, s * c, Ideal.mul_mem_left _ _ hc, ?_⟩
  rw [← add_left_inj c, ← evalq, e]
  ring

/-! ## Applying to the two charts -/

variable {A B A' B' D' : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [CommRing A'] [CommRing B'] [CommRing D']

/-- Reduction of a chart or the overlap. -/
structure Reduction (R : Type*) [CommRing R] [HenselianLocalRing R] [Algebra R D]
    (q : D →+* D') : Prop where
  surj : Function.Surjective q
  ker (x) : q x = 0 ↔ x ∈ ideal R D

/-- The special fiber is given by reductions. -/
structure Diagram (f : A →ₐ[R] D) (g : B →ₐ[R] D)
    (f' : A' →+* D') (g' : B' →+* D')
    (qA : A →+* A') (qB : B →+* B') (qD : D →+* D') : Prop where
  left : Reduction R qA
  right : Reduction R qB
  overlap : Reduction R qD
  comm_left (x) : f' (qA x) = qD (f x)
  comm_right (x) : g' (qB x) = qD (g x)

/-- Laurent hypotheses on the pair of charts in the total space. -/
def Pair (f : A →ₐ[R] D) (g : B →ₐ[R] D) : Prop :=
  ∃ t : Dˣ, Tails t f.range.toSubmodule g.range.toSubmodule ∧
    ∀ x : D, IsIntegral (base R t) x

variable {f : A →ₐ[R] D} {g : B →ₐ[R] D}
    {f' : A' →+* D'} {g' : B' →+* D'}
    {qA : A →+* A'} {qB : B →+* B'} {qD : D →+* D'}

private theorem Reduction.smul_range (h : Reduction R qA) {x : D} :
    x ∈ maximalIdeal R • f.range.toSubmodule ↔ ∃ a, qA a = 0 ∧ f a = x := by
  simp_rw [h.ker, mem_ideal]
  rw [show f.range.toSubmodule = f.toLinearMap.range from rfl,
    LinearMap.range_eq_map, ← Submodule.map_smul'', Submodule.mem_map]
  rfl

private theorem Reduction.idempotent (h : Reduction R qA) {x : A}
    (hx : IsIdempotentElem (qA x)) :
    (f x) ^ 2 - f x ∈ maximalIdeal R • f.range.toSubmodule :=
  h.smul_range.mpr ⟨x^2 - x, by rw [map_sub, map_pow, pow_two, hx.eq, sub_self],
    by rw [map_sub, map_pow]⟩

omit [HenselianLocalRing R] in
private theorem mul_range : f.range.toSubmodule * f.range.toSubmodule ≤ f.range.toSubmodule :=
  mul_le.mpr (fun _ hx _ hy => f.range.mul_mem hx hy)

/-- Matching idempotents on the special fiber come from matching elements
upstairs (not asserted idempotent upstairs). -/
theorem Diagram.lift (h : Diagram f g f' g' qA qB qD) (hp : Pair f g)
    {x : A'} {y : B'} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (he : f' x = g' y) : ∃ a b, qA a = x ∧ qB b = y ∧ f a = g b := by
  obtain ⟨a, rfl⟩ := h.left.surj x
  obtain ⟨b, rfl⟩ := h.right.surj y
  obtain ⟨t, ht, hint⟩ := hp
  rw [h.comm_left, h.comm_right, ← sub_eq_zero, ← map_sub,
    h.overlap.ker, mem_ideal] at he
  have unit (r) (hr : r ∈ maximalIdeal R) : IsUnit (1 - r) := by
    apply IsUnit.of_map (residue R)
    rw [map_sub, map_one, (residue_eq_zero_iff _).mpr hr, sub_zero]
    exact isUnit_one
  obtain ⟨z, hz, hz'⟩ := lift_matching ht hint mul_range mul_range unit
    ⟨a, rfl⟩ ⟨b, rfl⟩ (h.left.idempotent hx) (h.right.idempotent hy) he
  obtain ⟨c, hc, hc'⟩ := h.left.smul_range.mp hz
  obtain ⟨d, hd, hd'⟩ := h.right.smul_range.mp hz'
  exact ⟨a - c, b - d, by simp [hc], by simp [hd], by simp [hc', hd']⟩

section
variable {S T : Type*} [CommRing S] [CommRing T] [IsDomain T]

private theorem lift_root (hS : IsAIC S) (u : S →+* T) {y : T}
    {q : S[X]} (hq : q.Monic) :
    (q.map u).eval y = 0 → ∃ x, u x = y ∧ q.eval x = 0 := by
  refine hS.monic_induction (fun r => (r.map u).eval y = 0 →
    ∃ x, u x = y ∧ r.eval x = 0) ?_ ?_ q hq
  · simp
  · intro x q _ ih
    rw [Polynomial.map_mul, eval_mul, mul_eq_zero, Polynomial.map_sub,
      map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero]
    rintro (rfl | hy)
    · exact ⟨x, rfl, by simp⟩
    · obtain ⟨z, hz, hz'⟩ := ih hy
      exact ⟨z, hz, by simp [hz']⟩

private theorem lift_kummer (hS : IsAIC S) (u : S →+* T) (K : Kummer p T) :
    ∃ k : Kummer p S, k.map u = K := by
  obtain ⟨z, hz, hz'⟩ := lift_root hS u (y := K.ζ) (cyclotomic.monic p S)
    (by rw [map_cyclotomic, cyclotomic_prime]; simpa [eval_finsetSum] using K.root)
  exact ⟨⟨z, by simpa [cyclotomic_prime, eval_finsetSum] using hz'⟩, Kummer.ext hz⟩

private theorem fiber_domain (K : Kummer p T) {x y : T}
    (h : K.P x = K.P y) : ∃ i, K.op x (K.e i) = y := by
  let u := algebraMap T (FractionRing T)
  obtain ⟨i, hi⟩ := (K.map u).fiber_field (x := u x) (y := u y)
    (by rw [← map_P, ← map_P, h])
  refine ⟨i, IsFractionRing.injective T (FractionRing T) ?_⟩
  rw [map_op, map_e]
  exact hi
end

private theorem Reduction.extract (h : Reduction R qA) (hA : IsAIC A)
    {Ka : Kummer p A} {K : Kummer p D} (hK : Ka.map f.toRingHom = K)
    {a} (ha : a ∈ maximalIdeal R • f.range.toSubmodule) :
    ∃ x, K.P (f x) = a ∧ qA (Ka.P x) = 0 := by
  obtain ⟨a', ha', rfl⟩ := h.smul_range.mp ha
  obtain ⟨x, rfl⟩ := hA.kummer_surjective Ka a'
  subst K
  exact ⟨x, (Ka.map_P f.toRingHom x).symm, ha'⟩

private theorem decomp [IsDomain D] (h : Diagram f g f' g' qA qB qD) (hp : Pair f g)
    (hA : IsAIC A) (hB : IsAIC B)
    {Ka : Kummer p A} {Kb : Kummer p B} {K : Kummer p D}
    (hKa : Ka.map f.toRingHom = K) (hKb : Kb.map g.toRingHom = K)
    {d : D} (hd : K.P d ∈ ideal R D) :
    ∃ x y, qA (Ka.P x) = 0 ∧ qB (Kb.P y) = 0 ∧ qD (K.op (f x) (g y)) = qD d := by
  obtain ⟨t, ht, hint⟩ := hp
  obtain ⟨a, ha, b, hb, w, hw, e⟩ := solve_kummer ht hint K hd
  obtain ⟨x, hx, hx'⟩ := h.left.extract hA hKa ha
  obtain ⟨y, hy, hy'⟩ := h.right.extract hB hKb hb
  -- Comparing P-values now compares elements up to kernel.
  have : K.P (K.op (f x) (g y)) = K.P (K.op d w) := by
    rw [e, P_op, dir_pow, hx, hy]
  obtain ⟨i, hi⟩ := fiber_domain K this
  -- Absorb the kernel in y.
  let z := Kb.op y (Kb.e i)
  have hz : g z = K.op (g y) (K.e i) := by
    change g.toRingHom (Kb.op y _) = _
    rw [map_op, map_e, hKb]
    rfl
  refine ⟨x, z, hx', by simpa [z] using hy', ?_⟩
  rw [hz, ← op_assoc, hi, map_op, (h.overlap.ker _).mpr hw, op_zero]

variable (p) in
/-- Special-fiber Mayer–Vietoris decomposition. -/
theorem Diagram.decomposable [IsDomain D] (h : Diagram f g f' g' qA qB qD)
    (hp : Pair f g) (hA : IsAIC A) (hB : IsAIC B) :
    Decomposable p f' g' := by
  -- Arrange compatible cyclotomic roots.
  obtain ⟨Ka⟩ := hA.exists_kummer p
  let K := Ka.map f.toRingHom
  obtain ⟨Kb, hKb⟩ := lift_kummer hB g.toRingHom K
  refine Kummer.decomposable f' g' (Ka.map qA) (Kb.map qB) (K.map qD)
    (Kummer.ext (h.comm_left Ka.ζ)) ?_ ?_
  · rw [← hKb]
    exact Kummer.ext (h.comm_right Kb.ζ)
  -- Decompose special-fiber idempotents using a lift.
  intro d' hd'
  obtain ⟨d, rfl⟩ := h.overlap.surj d'
  have hd : K.P d ∈ ideal R D := by
    rw [← h.overlap.ker, map_P]
    exact (K.map qD).P_idem hd'
  obtain ⟨x, y, hx, hy, e⟩ := decomp h hp hA hB rfl hKb hd
  refine ⟨qA x, qB y, by rwa [← map_P], by rwa [← map_P], ?_⟩
  rw [h.comm_left, h.comm_right, ← map_op, e]

/-! ## Verifying the Laurent hypotheses -/

omit [HenselianLocalRing R]
variable {a : A} {b : B} {t : Dˣ}

private theorem tail
    (hf : letI := f.toRingHom.toAlgebra; IsLocalization.Away a D)
    (ha : f a = (t : D)) (x : D) :
    ∃ n : ℤ, ∀ i ≥ n, term t i * x ∈ f.range.toSubmodule := by
  let := f.toRingHom.toAlgebra
  have : IsLocalization.Away a D := hf
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj a x
  change x * f a ^ n = f y at hy
  refine ⟨n, fun i hi => ?_⟩
  lift i to ℕ using by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
  refine ⟨y * a ^ m, ?_⟩
  change f _ = _
  rw [map_mul, map_pow, ← hy, mul_assoc, ← pow_add, ha, mul_comm,
    term, zpow_natCast, Units.val_pow_eq_pow_val]

private theorem integral_chart (ha : f a = (t : D))
    (hint : (aeval (R := R) a).toRingHom.IsIntegral)
    (x : A) : IsIntegral (base R t) (f x) := by
  let v : base R t := ⟨term t 1, term_mem_base _⟩
  have e : ((base R t).val.comp (aeval v)) = f.comp (aeval a) := by
    ext
    simp [ha, v, term]
  apply RingHom.IsIntegralElem.of_comp (f := (aeval (R := R) v).toRingHom)
  change ((base R t).val.comp (aeval v)).toRingHom.IsIntegralElem _
  rw [e]
  exact (hint x).map f.toRingHom

theorem Pair.of_localization
    (hf : letI := f.toRingHom.toAlgebra; IsLocalization.Away a D)
    (hg : letI := g.toRingHom.toAlgebra; IsLocalization.Away b D)
    (hab : f a * g b = 1) (hint : (aeval (R := R) a).toRingHom.IsIntegral) :
    Pair f g := by
  let t : Dˣ := ⟨f a, g b, hab, (mul_comm ..).trans hab⟩
  refine ⟨t, fun x => ?_, fun x => ?_⟩
  · obtain ⟨m, hm⟩ := tail (t := t) hf rfl x
    obtain ⟨n, hn⟩ := tail (t := t⁻¹) hg rfl x
    refine ⟨max m n, fun i hi => ⟨hm i (le_trans (le_max_left ..) hi), ?_⟩⟩
    rw [term, zpow_neg, ← inv_zpow]
    exact hn i (le_trans (le_max_right ..) hi)
  · obtain ⟨n, hn⟩ := tail (t := t) hf rfl x
    obtain ⟨y, hy⟩ := hn n le_rfl
    refine IsIntegral.of_mul_unit
      (r := (⟨term t (-n), term_mem_base _⟩ : base R t)) (y := term t n) ?_ ?_
    · change term t (-n) * term t n = 1
      simp [term]
    · rw [mul_comm, ← hy]
      exact integral_chart (f := f) rfl hint y

end

end OAI.NumberTheory.Transcendence.Deep.PBC.Laurent
