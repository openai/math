module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Equations
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgActions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial algebra: Jacobian pairing input

Complements the IVHS calculation proved elsewhere in this directory.
The key consequences we will use for
the Jacobian dual `weights` (on a nonempty open) are:

* dimension formula;
* existence of one functional inducing a surjective map from velocities
  to the dual of canonical sections (for transversality);
* any endomorphism of this latter dual "commuting" with this family
  of pairings, as the velocity varies, is scalar (to control projectors).

Here we establish these given a condition `Rich` on the equation.
A subsequent file provides a Zariski open.
-/

@[expose] public section
noncomputable section
open Module Function MvPolynomial

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal
open MumfordTate.H.CI

abbrev P4 := MvPolynomial (Fin 4) ℂ
abbrev S (k : ℕ) := homogeneousSubmodule (Fin 4) ℂ k

variable {i j k : ℕ}

scoped instance (k : ℕ) : Module.Finite ℂ (S k) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

theorem finrank_S (k : ℕ) : finrank ℂ (S k) = (k+3).choose 3 := by
  rw [finrank_eq_card_basis (monoBasis _ _ _), Sym.card_sym_eq_choose, Fintype.card_fin,
    show 4+k-1 = k+3 by omega, ← Nat.choose_symm (show k ≤ k+3 by omega), Nat.add_sub_cancel_left]

theorem nonzero_S (k : ℕ) : ∃ a : S k, a.val ≠ 0 :=
  ⟨⟨_, isHomogeneous_X_pow 0 k⟩, pow_ne_zero _ (X_ne_zero _)⟩

/-- Product of homogeneous polynomials. -/
def times (h : i + j = k) : S i →ₗ[ℂ] S j →ₗ[ℂ] S k :=
  LinearMap.mk₂ ℂ (fun a b => ⟨a.val * b.val, by
    subst k
    exact IsHomogeneous.mul a.prop b.prop⟩)
    (fun _ _ _ => Subtype.ext (add_mul ..))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc ..))
    (fun _ _ _ => Subtype.ext (mul_add ..))
    (fun _ _ _ => Subtype.ext (mul_smul_comm ..))

@[simp] theorem times_val (h : i+j=k) (a b) :
    (times h a b).val = a.val * b.val := rfl

theorem times_induction (h : i+j=k) {M : S k → Prop}
    (mul : ∀ a b, M (times h a b))
    (add : ∀ x y, M x → M y → M (x+y))
    (p : S k) : M p := by
  have hmul : S i * S j = S k := by
    unfold S
    rw [← homogeneousSubmodule_one_pow _ i, ← homogeneousSubmodule_one_pow _ j, ← pow_add, h,
      homogeneousSubmodule_one_pow]
  let C (x : P4) := ∃ hx : x ∈ S k, M ⟨x,hx⟩
  have : C p.val := by
    refine Submodule.mul_induction_on (C := C) (M := S i) (N := S j) ?_ ?_ ?_
    · rw [hmul]; exact p.prop
    · intro a ha b hb
      exact ⟨(times h ⟨a,ha⟩ ⟨b,hb⟩).prop, mul ⟨a,ha⟩ ⟨b,hb⟩⟩
    · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨(S k).add_mem hx hy, add _ _ hx' hy'⟩
  exact this.choose_spec

private theorem scalar_prop (q : End ℂ (S k))
    (adj : ∀ (u v : S 1) (a b : S k), a.val * v.val = b.val * u.val →
      (q a).val * v.val = (q b).val * u.val)
    (h : i+j=k) (z : S i) (a b : S j) :
    (q (times h z a)).val * b.val = (q (times h z b)).val * a.val := by
  induction j generalizing i with
  | zero =>
    obtain ⟨x, hx⟩ := nonzero_S 1
    apply mul_right_cancel₀ hx
    rw [mul_assoc, mul_assoc]
    exact adj (times (zero_add _) a x) (times (zero_add _) b x) _ _
      (by simp only [times_val]; ring)
  | succ j ih =>
    induction a using times_induction (show j+1=j+1 from rfl) with
    | add a a' ha ha' =>
      simp only [map_add, Submodule.coe_add, add_mul, mul_add, ha, ha']
    | mul c u =>
      induction b using times_induction (show j+1=j+1 from rfl) with
      | add b b' hb hb' =>
        simp only [map_add, Submodule.coe_add, add_mul, mul_add, hb, hb']
      | mul d v =>
        -- cross u to v, then c to d
        let s := times h z (times rfl c v)
        have huv : (q (times h z (times rfl c u))).val * v.val = (q s).val * u.val :=
          adj u v _ _ (by simp only [s, times_val]; ring)

        have h' : i+1+j=k := by omega
        have he (e : S j) : times h' (times rfl z v) e = times h z (times rfl e v) :=
          Subtype.ext (by simp only [times_val]; ring)
        have hcd := ih h' (times rfl z v) c d
        rw [he, he] at hcd
        dsimp only [s] at huv
        rw [times_val, times_val, mul_comm d.val, ← mul_assoc, huv,
          mul_right_comm _ u.val, hcd, mul_assoc]

private theorem scalar_of_adj (q : End ℂ (S k))
    (adj : ∀ (u v : S 1) (a b : S k), a.val * v.val = b.val * u.val →
      (q a).val * v.val = (q b).val * u.val) :
    ∃ c : ℂ, ∀ b, q b = c • b := by
  obtain ⟨x, hx⟩ := nonzero_S k
  have : Nontrivial (S k) := ⟨x, 0, fun e => hx (congr_arg Subtype.val e)⟩
  obtain ⟨c, hc⟩ := q.exists_eigenvalue
  obtain ⟨a, ha⟩ := hc.exists_hasEigenvector
  refine ⟨c, fun b => Subtype.ext ?_⟩
  let z : S 0 := ⟨1, isHomogeneous_one _ _⟩
  have e (w) : times (zero_add k) z w = w := Subtype.ext (one_mul _)
  have h := scalar_prop q adj (zero_add k) z b a
  rw [e, e, ha.apply_eq_smul] at h
  apply mul_right_cancel₀ (show a.val ≠ 0 from fun eq => ha.2 (Subtype.ext eq))
  rw [h]
  simp only [Submodule.coe_smul_of_tower, smul_mul_assoc, mul_comm a.val]

variable (n : Deg)

abbrev mid := n.d-2 + (n.d-2)
abbrev can := S (n.d-4)
abbrev canDual := Dual ℂ (can n)

theorem d_can : n.d + (n.d-4) = mid n := by
  have := n.ge
  unfold mid
  omega

theorem finrank_can : finrank ℂ (can n) = n.p := by
  have := n.ge
  rw [finrank_S, show n.d-4+3 = n.d-1 by omega]
  rfl

/-- Pair with velocity polynomials. -/
def pair : Dual ℂ (S (mid n)) →ₗ[ℂ] S n.d →ₗ[ℂ] canDual n where
  toFun ψ :=
    { toFun := fun v => ψ ∘ₗ times (d_can n) v
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_apply (ψ v a) :
    pair n ψ v a = ψ (times (d_can n) v a) := rfl

theorem pair_injective : Injective (pair n) := by
  intro φ ψ eq
  refine LinearMap.ext ?_
  refine times_induction (d_can n) ?_ ?_
  · intro v a
    rw [← pair_apply, ← pair_apply, eq]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

def RichFunctional (ψ : Dual ℂ (S (mid n))) : Prop :=
  ∀ a : S (n.d-2), (∀ b, ψ (times rfl a b) = 0) → a = 0

namespace RichFunctional
variable {n} {ψ : Dual ℂ (S (mid n))}

theorem lower (h : RichFunctional n ψ)
    (hi : i ≤ n.d-2) (hij : j+i=mid n) (a : S i)
    (ha : ∀ v, ψ (times hij v a) = 0) : a = 0 := by
  obtain ⟨x, hx⟩ := nonzero_S (n.d-2-i)
  have h₁ : n.d-2-i+i = n.d-2 := by omega
  have h₂ : n.d-2+(n.d-2-i) = j := by unfold mid at hij; omega
  have eq : times h₁ x a = 0 := by
    apply h
    intro b
    rw [← ha (times h₂ b x)]
    congr 1
    exact Subtype.ext (by simp only [times_val]; ring)
  exact Subtype.ext ((mul_eq_zero.mp (congr_arg Subtype.val eq)).resolve_left hx)

theorem surj (h : RichFunctional n ψ) : Surjective (pair n ψ) := by
  apply LinearMap.flip_injective_iff₂.mp
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact h.lower (by omega) (d_can n) a (fun v => LinearMap.congr_fun ha v)

/-- Rigidity: a map on the canonical dual carrying this one pairing
to some other pairing must be scalar. -/
theorem scalar (h : RichFunctional n ψ) (φ) (p : End ℂ (canDual n))
    (comm : ∀ v, p (pair n ψ v) = pair n φ v) :
    ∃ c : ℂ, ∀ a, p a = c • a := by
  let q : End ℂ (can n) :=
    (evalEquiv ℂ _).symm.toLinearMap ∘ₗ p.dualMap ∘ₗ (evalEquiv ℂ _).toLinearMap
  have dual (a b) : p a b = a (q b) :=
    (LinearMap.congr_fun ((evalEquiv ℂ _).apply_symm_apply (p.dualMap (evalEquiv ℂ _ b))) a).symm
  suffices ∃ c : ℂ, ∀ a, q a = c • a by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun a => LinearMap.ext fun b => ?_⟩
    rw [dual, hc, map_smul, LinearMap.smul_apply]

  have := n.ge
  have d₁ : n.d-4+1=n.d-3 := by omega
  have d₂ : n.d-1+(n.d-3) = mid n := by unfold mid; omega
  have d₃ : n.d-1+1=n.d := by omega
  apply scalar_of_adj q
  intro u v a b hab
  suffices times d₁ (q a) v - times d₁ (q b) u = 0 from
    congr_arg Subtype.val (sub_eq_zero.mp this)
  apply h.lower (by omega) d₂
  intro w
  rw [map_sub, map_sub, sub_eq_zero]

  have assoc (x y) : times d₂ w (times d₁ x y) = times (d_can n) (times d₃ w y) x :=
    Subtype.ext (by simp only [times_val]; ring)
  simp only [assoc, ← pair_apply, ← dual, comm]
  rw [pair_apply, pair_apply, ← assoc, ← assoc,
    show times d₁ a v = times d₁ b u from Subtype.ext hab]

end RichFunctional

abbrev Form := Eqns n.fmt ℂ

def equation : Form n ≃ₗ[ℂ] S n.d where
  toFun f := ⟨f 0, f.homog 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨fun _ => p, fun _ => p.prop⟩
  left_inv f := Eqns.ext (fun i => congr_arg f (Subsingleton.elim 0 i))
  right_inv _ := rfl

theorem d_jac : n.d-1 + (n.d-3) = mid n := by
  have := n.ge
  unfold mid; omega

abbrev JacSource := Fin 4 → S (n.d-3)

def grad (i : Fin 4) : Form n →ₗ[ℂ] S (n.d-1) where
  toFun f := ⟨pderiv i (f 0), (f.homog 0).pderiv⟩
  map_add' _ _ := Subtype.ext (map_add (pderiv i) ..)
  map_smul' _ _ := Subtype.ext (map_smul (pderiv i).toLinearMap ..)

def jacobian : Form n →ₗ[ℂ] JacSource n →ₗ[ℂ] S (mid n) :=
  LinearMap.mk₂ ℂ (fun f a => ∑ i, times (d_jac n) (grad n i f) (a i))
    (fun _ _ _ => by simp [Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.smul_sum])
    (fun _ _ _ => by simp [Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.smul_sum])

variable (f : Form n)

theorem jacobian_apply (a) :
    jacobian n f a = ∑ i, times (d_jac n) (grad n i f) (a i) := rfl

theorem jacobian_single (i a) :
    jacobian n f (Pi.single i a) = times (d_jac n) (grad n i f) a := by
  rw [jacobian_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, map_zero]
  · simp

/-- Dual of Jacobian ring in middle degree. -/
def weights : Submodule ℂ (Dual ℂ (S (mid n))) :=
  (LinearMap.range (jacobian n f)).dualAnnihilator

theorem mem_weights (ψ) :
    ψ ∈ weights n f ↔ ∀ a, ψ (jacobian n f a) = 0 := by
  rw [weights, Submodule.mem_dualAnnihilator]
  exact ⟨fun h a => h _ ⟨a,rfl⟩, fun h => by rintro _ ⟨a,rfl⟩; exact h a⟩

theorem mem_weights' (ψ) :
    ψ ∈ weights n f ↔ ∀ i a, ψ (times (d_jac n) (grad n i f) a) = 0 := by
  rw [mem_weights]
  refine ⟨fun h i a => by rw [← jacobian_single]; exact h _, fun h a => ?_⟩
  simp [jacobian_apply, map_sum, h]

/-- Euler: weights automatically annihilate surface ideal. -/
theorem weights_ann {ψ} (h : ψ ∈ weights n f) (p : S (mid n)) (hp : p.val ∈ f.ideal) :
    ψ p = 0 := by
  have := n.ge
  obtain ⟨a, ha, hp'⟩ := f.exists_row (d := mid n) p.prop hp
  have he : p.val = a 0 * f 0 :=
    hp'.trans (Fintype.sum_eq_single 0 (fun i hi => (hi (Subsingleton.elim ..)).elim))
  have ha0 : (a 0).IsHomogeneous (mid n - n.d) := (ha 0).1
  let v : JacSource n := fun i => ⟨a 0 * X i, by
    have eq : mid n - n.d + 1 = n.d - 3 := by unfold mid; omega
    exact eq ▸ ha0.mul (isHomogeneous_X ..)⟩
  have eq : (n.d : ℂ) • p = jacobian n f v := by
    apply Subtype.ext
    rw [jacobian_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul, he,
      ← mul_smul_comm, ← (f.homog 0).sum_X_mul_pderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [times_val]
    change _ = pderiv i (f 0) * (a 0 * X i)
    ring
  have hψ := (mem_weights n f ψ).mp h v
  rw [← eq, map_smul] at hψ
  exact (smul_eq_zero.mp hψ).resolve_left (by exact_mod_cast show n.d ≠ 0 by omega)

theorem ideal_low (p : S i) (hp : p.val ∈ f.ideal) (hi : i < n.d) : p = 0 := by
  obtain ⟨a, ha, hp'⟩ := f.exists_row (d := i) p.prop hp
  have : ∀ j, a j = 0 := fun j => (ha j).2 hi
  exact Subtype.ext (hp'.trans (by simp [this]))

/-- Jacobian condition on the surface equation. -/
structure Rich : Prop where
  noSyz : Injective (jacobian n f)
  exists_functional : ∃ ψ ∈ weights n f, RichFunctional n ψ

private theorem choose3 (k : ℕ) :
    6 * (k+3).choose 3 = (k+1)*(k+2)*(k+3) := by
  rw [show 6 = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial, Nat.sub_zero, show k+3-1=k+2 by omega, show k+3-2=k+1 by omega]
  ring

private theorem dim_count :
    2*n.p + (mid n + 3).choose 3 =
      n.b + 4 * (n.d - 3 + 3).choose 3 := by
  obtain ⟨k, hk⟩ : ∃ k, n.d = k+4 := ⟨n.d-4, (Nat.sub_add_cancel n.ge).symm⟩
  unfold Deg.p Deg.b mid
  rw [hk, show (k+4)^2 - 4*(k+4) = k * (k+4) from
    Nat.sub_eq_of_eq_add (by ring), show k+4-1 = k+3 by omega,
    show k+4-2=k+2 by omega, show k+4-3=k+1 by omega]
  have e : (k+4)*(k*(k+4) + 6) - 3 = k^3 + 8*k^2 + 22*k + 21 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [e]
  linarith only [choose3 k, choose3 (k+1), choose3 (k+2+(k+2))]

theorem Rich.dim {n} {f} (h : Rich n f) :
    2*n.p + finrank ℂ (weights n f) = n.b := by
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (jacobian n f))
  rw [LinearMap.finrank_range_of_inj h.noSyz, finrank_pi_fintype] at eq
  simp only [finrank_S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at eq
  unfold weights
  have := dim_count n
  omega

/-! ## Fermat example -/

/-- Normalized to make derivatives monomials. -/
def fermat : Form n :=
  ⟨fun _ => (n.d : ℂ)⁻¹ • ∑ i : Fin 4, X i ^ n.d,
    fun _ => (S n.d).smul_mem _ ((S n.d).sum_mem (fun _ _ => isHomogeneous_X_pow ..))⟩

theorem grad_fermat (i) : (grad n i (fermat n)).val = X i ^ (n.d-1) := by
  change pderiv i ((n.d : ℂ)⁻¹ • ∑ j, X j ^ n.d) = _
  rw [Derivation.map_smul_of_tower, map_sum, Finset.sum_eq_single i]
  · rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
    exact_mod_cast show n.d ≠ 0 by have := n.ge; omega
  · intro j _ h
    rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne h, smul_zero, smul_zero]
  · simp

private theorem fermat_noSyz : Injective (jacobian n (fermat n)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [jacobian_apply] at ha
  funext i
  apply (monoCoeff ..).injective
  funext u
  rw [Pi.zero_apply, map_zero, Pi.zero_apply, monoCoeff_apply]
  have e := congr_arg (fun p : S (mid n) =>
    p.val.coeff (Finsupp.single i (n.d-1) + monoIndex u)) ha
  simp only [Submodule.coe_sum, coeff_sum, times_val, grad_fermat, X_pow_eq_monomial,
    Submodule.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at e
  rw [Finset.sum_eq_single i] at e
  · rwa [coeff_monomial_mul, one_mul] at e
  · intro j _ h
    rw [coeff_monomial_mul', ite_eq_right]
    intro hj
    have l := hj j
    rw [Finsupp.single_eq_same, Finsupp.add_apply, Finsupp.single_eq_of_ne h, zero_add] at l
    have k := Finsupp.le_degree j (monoIndex u)
    rw [degree_monoIndex] at k
    have := n.ge
    omega
  · simp

/-!
Explicit catalectic functional at Fermat, bypassing strong Lefschetz.

Pair the four variables into two pairs. Our functional ψ only reads off
coefficients on monomials balanced within each pair. Since each exponent
of such a monomial (of total degree 2d-4) is at most d-2, ψ annihilates
the Fermat Jacobian ideal.

For a balanced monomial our functional returns s^(-w^2), where w is the
degree in the first pair and s a sufficiently small nonzero parameter.
Strict convexity gives "diagonal" dominance: scale the monomial basis
of degree d-2 by s^(2w^2). In that basis and its permutation (swap
within each pair), the pairing matrix tends to identity.
-/

namespace Moments

private abbrev Exp4 := Fin 4 →₀ ℕ
private abbrev Balanced (e : Exp4) := e 0 = e 1 ∧ e 2 = e 3
private def w (e : Exp4) : ℤ := e 0 + (e 1 : ℤ)

private def moment (s : ℂ) : Dual ℂ P4 :=
  (basisMonomials _ _).constr ℂ (fun e => if Balanced e then s ^ (-(w e ^ 2)) else 0)

private theorem moment_apply (s : ℂ) (e) :
    moment s (monomial e 1) = if Balanced e then s ^ (-(w e ^ 2)) else 0 := by
  have hb : basisMonomials _ ℂ e = monomial e 1 := by simp
  rw [moment, ← hb, Basis.constr_basis]

private theorem balanced_le {e : Exp4} (h : Balanced e) (i : Fin 4) :
    2 * e i ≤ Finsupp.degree e := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]
  rcases h with ⟨h₁,h₂⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> omega

private def phi (s : ℂ) := moment s ∘ₗ (S (mid n)).subtype

private theorem phi_mem (s : ℂ) : phi n s ∈ weights n (fermat n) := by
  rw [mem_weights']
  intro i
  suffices phi n s ∘ₗ (times (d_jac n) (grad n i (fermat n))) = 0 from
    fun a => LinearMap.congr_fun this a
  apply (monoBasis ..).ext
  intro m
  simp only [phi, LinearMap.comp_apply, Submodule.coe_subtype, times_val, grad_fermat,
    X_pow_eq_monomial, monoBasis_apply, monomial_mul_monomial, mul_one, moment_apply,
    LinearMap.zero_apply]
  rw [ite_eq_right]
  intro h
  have hi := balanced_le h i
  rw [Finsupp.add_apply, Finsupp.single_eq_same, map_add, Finsupp.degree_single, degree_monoIndex]
    at hi
  have := n.ge
  omega

private def flip (e : Exp4) : Exp4 :=
  Finsupp.equivFunOnFinite.symm ![e 1, e 0, e 3, e 2]

private theorem balanced_flip (e e') :
    Balanced (e + flip e') ↔
      e 0 + e' 1 = e 1 + e' 0 ∧ e 2 + e' 3 = e 3 + e' 2 := by
  simp [Balanced, flip]

private theorem degree_flip (e) : Finsupp.degree (flip e) = Finsupp.degree e := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_four, flip]
  omega

private theorem w_flip (e e') : w (e + flip e') = w e + w e' := by
  simp [w, flip]; omega

private theorem flip_unique (e e') (hb : Balanced (e + flip e'))
    (hd : Finsupp.degree e = Finsupp.degree e') (hw : w e = w e') :
    e = e' := by
  rw [balanced_flip] at hb
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hd
  unfold w at hw
  ext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> omega

private abbrev Index := Sym (Fin 4) (n.d-2)

private def mat (s : ℂ) : Matrix (Index n) (Index n) ℂ :=
  Matrix.of fun e' e => if Balanced (monoIndex e + flip (monoIndex e'))
    then s ^ ((w (monoIndex e) - w (monoIndex e')) ^ 2) else 0

private theorem mat_zero : mat n 0 = 1 := by
  ext e' e
  rw [mat, Matrix.of_apply, Matrix.one_apply]
  by_cases he : e' = e
  · subst e'
    simp [balanced_flip, add_comm]
  rw [ite_eq_right he]
  split
  · rename_i hb
    rw [zero_zpow]
    intro h
    exact he (monoIndex_injective (flip_unique _ _ hb (by rw [degree_monoIndex, degree_monoIndex])
      (sub_eq_zero.mp (sq_eq_zero_iff.mp h))).symm)
  · rfl

open Filter Topology in
private theorem mat_unit : ∃ s : ℂ, s ≠ 0 ∧ IsUnit (mat n s) := by
  have c : Continuous (mat n) := by
    apply continuous_matrix
    intro e' e
    simp only [mat, Matrix.of_apply]
    split_ifs
    · exact continuous_id.zpow₀ _ (fun _ => .inr (sq_nonneg _))
    · exact continuous_const
  have ev : ∀ᶠ s in 𝓝 (0 : ℂ), (mat n s).det ≠ 0 :=
    c.matrix_det.continuousAt.eventually_ne (by rw [mat_zero, Matrix.det_one]; exact one_ne_zero)
  obtain ⟨s, hs, hs'⟩ := (((show ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 from self_mem_nhdsWithin)).and (ev.filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ)))).exists
  exact ⟨s, hs, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs')⟩

private theorem realizes_mat {s : ℂ} (hs : s ≠ 0) :
    ∃ (b : Basis (Index n) ℂ (S (n.d-2))) (c : Index n → S (n.d-2)),
      ∀ e' e, phi n s (times rfl (b e) (c e')) = mat n s e' e := by
  let z (e : Index n) : ℂˣ := Units.mk0 (s ^ (2 * w (monoIndex e) ^ 2)) (zpow_ne_zero _ hs)
  let c (e : Index n) : S (n.d-2) :=
    ⟨monomial (flip (monoIndex e)) 1, isHomogeneous_monomial _ (by
      rw [degree_flip, degree_monoIndex])⟩
  refine ⟨(monoBasis ..).unitsSMul z, fun e => (z e : ℂ) • c e, fun e' e => ?_⟩
  rw [Basis.unitsSMul_apply, Units.smul_def]
  simp only [map_smul, LinearMap.smul_apply]
  simp only [phi, LinearMap.comp_apply, Submodule.coe_subtype, times_val, monoBasis_apply, c,
    monomial_mul_monomial, mul_one, moment_apply, mat, Matrix.of_apply, z, Units.val_mk0, smul_eq_mul]
  split
  · rw [w_flip, ← zpow_add₀ hs, ← zpow_add₀ hs]
    congr 1
    ring
  · simp

end Moments

open Moments in
theorem rich_fermat : Rich n (fermat n) := by
  obtain ⟨s, hs, h⟩ := mat_unit n
  obtain ⟨b, c, hc⟩ := realizes_mat n hs
  refine ⟨fermat_noSyz n, phi n s, phi_mem n s, ?_⟩
  intro a ha
  apply b.equivFun.injective
  apply Matrix.mulVec_injective_of_isUnit h
  rw [map_zero, Matrix.mulVec_zero]
  funext e'
  have h0 := ha (c e')
  rw [← b.sum_repr a] at h0
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hc, smul_eq_mul] at h0
  simpa [Matrix.mulVec, dotProduct, mul_comm] using h0

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal
