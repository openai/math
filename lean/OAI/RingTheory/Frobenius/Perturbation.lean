module

public import OAI.RingTheory.AbsoluteDerivation.Basic
public import OAI.RingTheory.Frobenius.MonomialBound
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.MetricSpace.Contracting
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Perturbing a ring homomorphism on a p-basis

A distortion bound on a p-basis lets us control the change of a ring
homomorphism by its change on the basis. We bound the error of linear
approximation by a derivation (`IsPBasis.quadratic_error`) and prove
uniqueness of a small perturbation with prescribed values on the basis
(`IsPBasis.perturb_unique`).

For a complete target, lift straight lines on the basis to a formal
deformation. The coefficient estimates give a radius of convergence
greater than one, so evaluation at one realizes the perturbation
(`IsPBasis.exists_perturbation`). For a complete ultrametric field, small
motions of its p-basis extend to isometric automorphisms fixing every
perfect subfield (`IsPBasis.exists_isometricEquiv_of_close`).
-/

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean

section

variable {ι E A : Type*} [Finite ι] [NormedField E] {p : ℕ} {x : ι → E} {a : ℝ}

/-- Propagate a bound `P radius y` from a p-basis `x` and from p-th powers, through the
finite monomial expansion of any element. The cost in the radius is the basis distortion. -/
public theorem IsPBasis.induction_on_norm [NeZero p] (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (P : ℝ → E → Prop)
    (basis : ∀ i, P ‖x i‖ (x i))
    (power : ∀ y, P ‖y ^ p‖ (y ^ p))
    (mul : ∀ y z, P ‖y‖ y → P ‖z‖ z → P ‖y * z‖ (y * z))
    (mono : ∀ y s, ‖y‖ ≤ s → P ‖y‖ y → P s y)
    (add : ∀ s y z, P s y → P s z → P s (y + z))
    (y : E) : P (a * ‖y‖) y := by
  classical
  let := Fintype.ofFinite ι
  have hone : P ‖(1 : E)‖ 1 := by simpa only [one_pow] using power 1
  have hpow (i : ι) (n : ℕ) : P ‖x i ^ n‖ (x i ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih => rw [pow_succ]; exact mul _ _ ih (basis i)
  obtain ⟨c, rfl⟩ := hx.spanning y
  conv => rhs; rw [pSum_eq]
  refine Finset.sum_induction_nonempty _ _ (add _) Finset.univ_nonempty fun e _ =>
    mono _ _ (ha c e) (mul _ _ (power _) ?_)
  rw [pMonomial_eq]
  exact Finset.prod_induction _ (fun z => P ‖z‖ z) mul hone fun i _ => hpow i _

variable [NormedCommRing A] [Fact p.Prime] [CharP E p] {u d : ℝ}

private theorem diff_nonneg {f g : E →+* A} (h : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖) :
    0 ≤ d := by
  simpa only [norm_one, mul_one] using (norm_nonneg _).trans (h 1)

variable [IsUltrametricDist A]

/-- Linearization with errors on the basis. If the difference of two maps has operator
norm at most `d ≤ 1`, and on the p-basis agrees with a derivation up to errors of
relative size `u ≥ d²`, then the global error has operator norm at most `a * u`. -/
public theorem IsPBasis.linearization_error
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd : d ≤ 1) (hu : d ^ 2 ≤ u)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (D : AbsoluteDerivation f) (hgx : ∀ i, ‖g (x i) - f (x i) - D (x i)‖ ≤ u * ‖x i‖)
    (y : E) : ‖g y - f y - D y‖ ≤ a * u * ‖y‖ := by
  have hp : p.Prime := Fact.out
  have hu₀ := (sq_nonneg _).trans hu
  rw [mul_comm a u, mul_assoc]
  refine hx.induction_on_norm ha (fun s z => ‖g z - f z - D z‖ ≤ u * s) hgx ?_ ?_
    (fun _ _ h h' => h'.trans (mul_le_mul_of_nonneg_left h hu₀)) ?_ y
  · -- On a p-th power the derivation is zero and the difference gains d^p ≤ u.
    intro z
    rcases subsingleton_or_nontrivial A with h | h
    · rw [Subsingleton.elim (_ - D _) 0, norm_zero]
      exact mul_nonneg hu₀ (norm_nonneg _)
    have := charP_of_injective_ringHom f.injective p
    rw [D.apply_pow_charP_eq_zero, sub_zero, map_pow, map_pow, ← sub_pow_char, norm_pow z]
    refine (norm_pow_le' _ hp.pos).trans ((pow_le_pow_left₀ (norm_nonneg _) (hg z) p).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (diff_nonneg hg) hd hp.two_le).trans hu)
      (pow_nonneg (norm_nonneg _) _)
  · -- For a product the extra quadratic term costs only d² ≤ u.
    intro z w hz hw
    rw [show g (z * w) - f (z * w) - D (z * w) =
      (g z - f z - D z) * f w + f z * (g w - f w - D w) + (g z - f z) * (g w - f w)
      by rw [map_mul, map_mul, D.leibniz]; ring, norm_mul]
    apply Ultrametric.add
    · apply Ultrametric.add
      · rw [← mul_assoc]
        exact norm_mul_le_of_le hz (hf w)
      · rw [mul_left_comm]
        exact norm_mul_le_of_le (hf z) hw
    · refine (norm_mul_le_of_le (hg z) (hg w)).trans ?_
      rw [mul_mul_mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_right hu (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro _ z w hz hw
    rw [map_add, map_add, map_add, add_sub_add_comm, add_sub_add_comm]
    exact Ultrametric.add hz hw

/-- First-order approximation by the derivation realizing the prescribed differences on
the p-basis. -/
public theorem IsPBasis.quadratic_error
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd : d ≤ 1)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (D : AbsoluteDerivation f) (hgx : ∀ i, D (x i) = g (x i) - f (x i))
    (y : E) : ‖g y - f y - D y‖ ≤ a * d ^ 2 * ‖y‖ := by
  refine hx.linearization_error ha hd le_rfl hf hg D (fun i => ?_) y
  rw [hgx, sub_self, norm_zero]
  exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

/-- Lipschitz estimate: for sufficiently close maps, differences of values everywhere
are controlled by differences on the p-basis. -/
public theorem IsPBasis.perturb_lipschitz
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (had : a * d < 1) (hu : 0 ≤ u)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (hgx : ∀ i, ‖g (x i) - f (x i)‖ ≤ u * ‖x i‖) :
    ∀ y, ‖g y - f y‖ ≤ a * u * ‖y‖ := by
  have ha₁ := ha.one_le
  have ha₀ := zero_le_one.trans ha₁
  let S := {e : ℝ | ∀ y, ‖g y - f y‖ ≤ e * ‖y‖}
  obtain ⟨e, he, hemin⟩ : ∃ e, IsLeast S e := by
    have hc : IsClosed S := by
      dsimp [S]
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun y => ?_
      exact isClosed_le continuous_const (continuous_id.mul continuous_const)
    exact ⟨_, hc.isLeast_csInf ⟨d, hg⟩ ⟨0, fun _ h => diff_nonneg h⟩⟩
  have hae := (mul_le_mul_of_nonneg_left (hemin hg) ha₀).trans_lt had
  have he₁ := (le_mul_of_one_le_left (diff_nonneg he) ha₁).trans hae.le
  -- Linearization with the zero derivation gives e ≤ a max(e²,u).
  have hm : e ≤ a * max (e ^ 2) u := hemin <| by
    simpa only [S, Set.mem_ofPred_eq, AbsoluteDerivation.zero_apply, sub_zero] using
      hx.linearization_error ha he₁ (le_max_left _ u) hf he 0 (fun i => by
        rw [AbsoluteDerivation.zero_apply, sub_zero]
        exact (hgx i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  have heu : e ≤ a * u := by
    rw [mul_max_of_nonneg _ _ ha₀, sq, ← mul_assoc] at hm
    by_contra! hh
    have he₀ := (mul_nonneg ha₀ hu).trans_lt hh
    exact (not_lt_of_ge hm) (max_lt (mul_lt_of_lt_one_left he₀ hae) hh)
  exact fun y => (he y).trans (mul_le_mul_of_nonneg_right heu (norm_nonneg _))

/-- Uniqueness of a sufficiently small perturbation agreeing on a p-basis. -/
public theorem IsPBasis.perturb_unique
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (had : a * d < 1)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (hgx : ∀ i, f (x i) = g (x i)) : f = g := by
  refine RingHom.ext fun y => Eq.symm ?_
  simpa [sub_eq_zero] using hx.perturb_lipschitz ha had (le_refl 0) hf hg (by simp [hgx]) y

omit [IsUltrametricDist A] in
/-- Close maps agree on every element admitting iterated roots, in particular on any
perfect subfield. -/
public theorem eq_of_iterated_roots (hd : d < 1)
    {f g : E →+* A} (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    {y : E} (hy : ∀ n : ℕ, ∃ z, z ^ p ^ n = y) : g y = f y := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim ..
  have := charP_of_injective_ringHom f.injective p
  have hp : p.Prime := Fact.out
  have hg' (n : ℕ) : ‖g y - f y‖ ≤ d ^ p ^ n * ‖y‖ := by
    obtain ⟨z, rfl⟩ := hy n
    rw [map_pow, map_pow, ← sub_pow_char_pow, norm_pow z, ← mul_pow]
    exact (norm_pow_le' _ (pow_pos hp.pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hg z) _)
  simpa [sub_eq_zero] using ge_of_tendsto'
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (diff_nonneg hg) hd).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).mul_const ‖y‖) hg'

/-! ## Formal deformations -/

open _root_.PowerSeries

/-- Bounds on a prefix of the coefficients. -/
private def CoefficientBounds (r : ℝ) (n : ℕ) (F : PowerSeries A) (s : ℝ) : Prop :=
  ∀ i, i ≤ n → ‖coeff i F‖ * r ^ i ≤ s

variable {r : ℝ}

namespace CoefficientBounds

variable {n : ℕ} {F G : PowerSeries A} {s t : ℝ}

omit [IsUltrametricDist A] in
private theorem mono (h : CoefficientBounds r n F s) (hst : s ≤ t) : CoefficientBounds r n F t :=
  fun i hi => (h i hi).trans hst

private theorem weighted_add {w : ℝ} (hw : 0 ≤ w) (x y : A)
    (hx : ‖x‖ * w ≤ s) (hy : ‖y‖ * w ≤ s) : ‖x + y‖ * w ≤ s := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max x y) hw).trans ?_
  rw [max_mul_of_nonneg _ _ hw]
  exact max_le hx hy

private theorem add (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) (hG : CoefficientBounds r n G s) :
    CoefficientBounds r n (F + G) s := by
  intro i hi
  rw [map_add]
  exact weighted_add (pow_nonneg hr _) _ _ (hF i hi) (hG i hi)

omit [IsUltrametricDist A] in
private theorem nonneg (hF : CoefficientBounds r n F s) : 0 ≤ s :=
  le_trans (by rw [pow_zero, mul_one]; exact norm_nonneg _) (hF 0 (Nat.zero_le _))

private theorem mul (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) (hG : CoefficientBounds r n G t) :
    CoefficientBounds r n (F * G) (s * t) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun z => ‖z‖ * r ^ i ≤ s * t)
    (weighted_add (pow_nonneg hr _)) ?_ ?_
  · rw [norm_zero, zero_mul]
    exact mul_nonneg hF.nonneg hG.nonneg
  · intro j hj
    obtain rfl := Finset.mem_antidiagonal.mp hj
    refine (mul_le_mul_of_nonneg_right (norm_mul_le ..) (pow_nonneg hr _)).trans ?_
    rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hF _ (by omega)) (hG _ (by omega))
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) hF.nonneg

omit [IsUltrametricDist A] in
/-- Frobenius improves a prefix bound, both in size and in length. -/
private theorem frob [CharP A p] (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) :
    CoefficientBounds r (n + 1) (F ^ p) (s ^ p) := by
  have hp : p.Prime := Fact.out
  have pow_eq : F ^ p = map (frobenius A p) (expand p hp.ne_zero F) :=
    (MvPowerSeries.map_frobenius_expand p hp.ne_zero).symm
  intro i hi
  rw [pow_eq, coeff_map, coeff_expand]
  split
  next h =>
    have hin : i / p ≤ n := Nat.lt_succ_iff.mp <|
      (Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self (Nat.succ_pos n) hp.one_lt)
    rw [frobenius_def,
      show r ^ i = (r ^ (i / p)) ^ p by rw [← pow_mul, Nat.div_mul_cancel h]]
    refine (mul_le_mul_of_nonneg_right (norm_pow_le' _ hp.pos)
      (pow_nonneg (pow_nonneg hr _) _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (hF _ hin) _
  next =>
    rw [map_zero, norm_zero, zero_mul]
    exact pow_nonneg hF.nonneg _

end CoefficientBounds

/-- Compare two homomorphisms into a power series ring, coefficientwise at radius `r`.
Assume the first is norm nonincreasing. To get relative error `a*u` on every coefficient
of a difference, it suffices to have it on constant coefficients, and to have relative
error `u` on all coefficients when moving the members of a p-basis of distortion `a`
(with `a² u ≤ 1`). -/
public theorem IsPBasis.norm_coeff_sub_le
    (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : a ^ 2 * u ≤ 1)
    {f g : E →+* PowerSeries A}
    (hf : ∀ y n, ‖PowerSeries.coeff n (f y)‖ * r ^ n ≤ ‖y‖)
    (hg : ∀ y, ‖constantCoeff (g y - f y)‖ ≤ a * u * ‖y‖)
    (hgx : ∀ i n, ‖PowerSeries.coeff n (g (x i) - f (x i))‖ * r ^ n ≤ u * ‖x i‖)
    (y : E) (n : ℕ) :
    ‖PowerSeries.coeff n (g y - f y)‖ * r ^ n ≤ a * u * ‖y‖ := by
  have ha₀ := zero_le_one.trans ha.one_le
  have hau : a * u ≤ 1 := by
    rw [sq, mul_assoc] at hu'
    exact (le_mul_of_one_le_left (mul_nonneg ha₀ hu) ha.one_le).trans hu'
  have hu₁ := (le_mul_of_one_le_left hu ha.one_le).trans hau
  have hp : p.Prime := Fact.out
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (PowerSeries.coeff n _) 0, norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg ha₀ hu) (norm_nonneg _)
  have := charP_of_injective_ringHom (constantCoeff.comp f).injective p
  have := charP_of_injective_ringHom f.injective p
  suffices CoefficientBounds r n (g y - f y) (a * u * ‖y‖) from this _ le_rfl
  induction n generalizing y with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [coeff_zero_eq_constantCoeff, pow_zero, mul_one]
    exact hg _
  | succ n ih =>
    have hf' (z : E) : CoefficientBounds r (n + 1) (f z) ‖z‖ := fun i _ => hf z i
    rw [mul_comm a u, mul_assoc]
    -- To extend the bound a*u through index n+1, we propagate bound u through index
    -- n+1 on generators. On p-th powers this follows from the bound through n,
    -- since Frobenius shifts positive indices and (a*u)^p ≤ u.
    refine hx.induction_on_norm ha (fun s z => CoefficientBounds r (n + 1) (g z - f z) (u * s))
      (fun i j _ => hgx i j) ?_ ?_
      (fun _ _ h h' => h'.mono (mul_le_mul_of_nonneg_left h hu)) ?_ y
    · intro z
      rw [map_pow, map_pow, ← sub_pow_char, norm_pow z]
      refine ((ih z).frob hr).mono ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
      calc
        (a * u) ^ p ≤ (a * u) ^ 2 := pow_le_pow_of_le_one (mul_nonneg ha₀ hu) hau hp.two_le
        _ = a ^ 2 * u * u := by ring
        _ ≤ u := mul_le_of_le_one_left hu hu'
    · intro z w hz hw
      have hgw : CoefficientBounds r (n + 1) (g w) ‖w‖ := by
        rw [← sub_add_cancel (g w) (f w)]
        exact (hw.mono (mul_le_of_le_one_left (norm_nonneg _) hu₁)).add hr (hf' w)
      rw [show g (z * w) - f (z * w) = (g z - f z) * g w + f z * (g w - f w)
        by rw [map_mul, map_mul]; ring, norm_mul]
      apply CoefficientBounds.add hr
      · rw [← mul_assoc]
        exact hz.mul hr hgw
      · rw [mul_left_comm]
        exact (hf' z).mul hr hw
    · intro _ z w hz hw
      rw [map_add, map_add, add_sub_add_comm]
      exact hz.add hr hw

/-- Coefficient propagation for a formal deformation of a contractive homomorphism,
assuming bounds on a p-basis. -/
public theorem IsPBasis.norm_coeff_le
    (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : a ^ 2 * u ≤ 1)
    {g : E →+* PowerSeries A}
    (hg : ∀ y, ‖constantCoeff (g y)‖ ≤ ‖y‖)
    (hgx : ∀ i n, n ≠ 0 → ‖PowerSeries.coeff n (g (x i))‖ * r ^ n ≤ u * ‖x i‖)
    (y : E) (n : ℕ) (hn : n ≠ 0) :
    ‖PowerSeries.coeff n (g y)‖ * r ^ n ≤ a * u * ‖y‖ := by
  let f := C.comp (constantCoeff.comp g)
  have hf (z : E) (m : ℕ) : ‖PowerSeries.coeff m (f z)‖ * r ^ m ≤ ‖z‖ := by
    cases m with
    | zero => simpa [f] using hg z
    | succ => simp [f]
  have hg' (z : E) : ‖constantCoeff (g z - f z)‖ ≤ a * u * ‖z‖ := by
    simpa [f] using mul_nonneg (mul_nonneg (zero_le_one.trans ha.one_le) hu) (norm_nonneg z)
  have hgx' (i : ι) (m : ℕ) :
      ‖PowerSeries.coeff m (g (x i) - f (x i))‖ * r ^ m ≤ u * ‖x i‖ := by
    cases m with
    | zero => simpa [f] using mul_nonneg hu (norm_nonneg (x i))
    | succ m => simpa [f] using hgx i _ (Nat.succ_ne_zero m)
  simpa [f, coeff_C, hn] using hx.norm_coeff_sub_le ha hr hu hu' hf hg' hgx' y n

end

/-! ## Specializing a convergent deformation -/

open _root_.PowerSeries

variable {ι E A : Type*} [Finite ι] [NormedField E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {x : ι → E} {a u : ℝ}
variable [NormedCommRing A] [CompleteSpace A]

/-- Specialize an absolutely convergent formal deformation at 1. -/
private theorem specialize_one (F : E →+* PowerSeries A)
    (h : ∀ y, Summable (fun n => ‖coeff n (F y)‖)) :
    ∃ g : E →+* A, ∀ y, g y = constantCoeff (F y) + ∑' n : ℕ, coeff (n + 1) (F y) := by
  let g : E →+* A := {
    toFun y := ∑' n, coeff n (F y)
    map_one' := by simp [coeff_one]
    map_mul' y z := by
      simp only [map_mul, coeff_mul]
      exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (h y) (h z)).symm
    map_zero' := by simp
    map_add' y z := by
      simp only [map_add]
      exact (h y).of_norm.tsum_add (h z).of_norm
  }
  refine ⟨g, fun y => ?_⟩
  rw [← coeff_zero_eq_constantCoeff]
  exact (h y).of_norm.tsum_eq_zero_add

/-- Let `f` be a contracting map of a normed field into a complete ultrametric normed
commutative ring. Then any sufficiently small perturbation of the images of the members
of a p-basis `x` is realized by perturbing `f`.

For uniqueness, see `IsPBasis.perturb_unique` (here `a * (a * u) < 1`). -/
public theorem IsPBasis.exists_perturbation [IsUltrametricDist A]
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a ^ 2 * u < 1)
    {f : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖)
    {Y : ι → A} (hY : ∀ i, ‖Y i - f (x i)‖ ≤ u * ‖x i‖) :
    ∃ g : E →+* A, (∀ y, ‖g y - f y‖ ≤ a * u * ‖y‖) ∧ ∀ i, g (x i) = Y i := by
  have hau := mul_nonneg (zero_le_one.trans ha.one_le) hu
  obtain ⟨F, hF, hFx⟩ : ∃ F : E →+* PowerSeries A,
      (∀ y, constantCoeff (F y) = f y) ∧
      (∀ i, F (x i) = C (f (x i)) + monomial 1 (Y i - f (x i))) :=
    (hx.existsUnique_powerSeriesLift _ _ (fun i => by
      rw [← coeff_zero_eq_constantCoeff, map_add, coeff_C, coeff_monomial]; simp)).exists
  -- Radius slightly larger than one still meets the smallness hypothesis.
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 1 < r ∧ a ^ 2 * (u * r) < 1 := by
    have hc : Continuous (fun r => a ^ 2 * (u * r)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    exact ((hc.tendsto 1).eventually_lt_const (by rwa [mul_one])).exists_gt
  have hr₀ := zero_lt_one.trans hr
  have hb (y : E) (n : ℕ) :
      ‖PowerSeries.coeff (n + 1) (F y)‖ * r ^ n ≤ a * u * ‖y‖ := by
    refine le_of_mul_le_mul_right ?_ hr₀
    rw [mul_assoc, ← pow_succ, mul_right_comm _ ‖y‖, mul_assoc a u]
    refine hx.norm_coeff_le ha hr₀.le (mul_nonneg hu hr₀.le) hr'.le
      (fun z => by rw [hF]; exact hf z) ?_ y _ (Nat.succ_ne_zero n)
    intro i m hm
    rw [hFx, map_add, coeff_C, ite_eq_right hm, zero_add, coeff_monomial]
    split
    next h =>
      rw [h, pow_one, mul_right_comm u]
      exact mul_le_mul_of_nonneg_right (hY i) hr₀.le
    next =>
      rw [norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hu hr₀.le) (norm_nonneg _)
  have hs (y : E) : Summable (fun n => ‖PowerSeries.coeff n (F y)‖) := by
    have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hr₀.le) (inv_lt_one_of_one_lt₀ hr)
    refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left (a * u * ‖y‖))
    rw [inv_pow, le_mul_inv_iff₀ (pow_pos hr₀ _)]
    exact hb y n
  obtain ⟨g, hg⟩ := specialize_one F hs
  refine ⟨g, fun y => ?_, fun i => ?_⟩
  · rw [hg, hF, add_sub_cancel_left]
    exact Ultrametric.tsum (mul_nonneg hau (norm_nonneg _)) fun n =>
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr.le)).trans (hb y n)
  · rw [hg, hF, hFx]
    simp [coeff_monomial, -map_sub]

/-- An additive self-map close enough to the identity is surjective. -/
private theorem surjective_of_close_id {B : Type*} [NormedAddCommGroup B] [CompleteSpace B]
    {d : ℝ} (hd₀ : 0 ≤ d) (hd : d < 1)
    {f : B →+ B} (hf : ∀ z, ‖f z - z‖ ≤ d * ‖z‖) : Function.Surjective f := by
  intro y
  have h : ContractingWith ⟨d, hd₀⟩ (fun z => y - (f z - z)) := by
    refine ⟨hd, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    rw [dist_sub_left, dist_eq_norm, sub_sub_sub_comm, ← map_sub, dist_eq_norm]
    exact hf _
  let z := ContractingWith.fixedPoint _ h
  have hz : y - (f z - z) = z := h.fixedPoint_isFixedPt
  exact ⟨z, by rwa [sub_eq_iff_eq_add, add_sub_cancel, eq_comm] at hz⟩

/-- Realize a small change of p-basis by an isometric field automorphism. This automorphism
fixes every perfect subfield by `eq_of_iterated_roots`. -/
public theorem IsPBasis.exists_isometricEquiv_of_close [IsUltrametricDist E] [CompleteSpace E]
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a ^ 2 * u < 1)
    {Y : ι → E} (hY : ∀ i, ‖Y i - x i‖ ≤ u * ‖x i‖) :
    ∃ e : E ≃+* E, (∀ y, ‖e y‖ = ‖y‖) ∧
      (∀ y, ‖e y - y‖ ≤ a * u * ‖y‖) ∧ ∀ i, e (x i) = Y i := by
  have hau₀ := mul_nonneg (zero_le_one.trans ha.one_le) hu
  have hau : a * u < 1 := by
    rw [sq, mul_assoc] at hu'
    exact (le_mul_of_one_le_left hau₀ ha.one_le).trans_lt hu'
  obtain ⟨g, hg, hgx⟩ := hx.exists_perturbation ha hu hu' (f := RingHom.id E) (fun _ => le_rfl) hY
  have hsurj : Function.Surjective g :=
    surjective_of_close_id hau₀ hau (f := g.toAddMonoidHom) hg
  exact ⟨RingEquiv.ofBijective g ⟨g.injective, hsurj⟩,
    fun y => Ultrametric.norm_eq_of_le (hg y) hau, hg, hgx⟩

end OAI.RingTheory.Frobenius
