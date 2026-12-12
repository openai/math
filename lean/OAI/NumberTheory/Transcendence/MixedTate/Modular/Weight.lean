module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform
import OAI.NumberTheory.Transcendence.MixedTate.Modular.SimplicityInputs
import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

abbrev wt (m : ℕ) : ℤ := (m : ℤ) + 2
abbrev Forms (m N : ℕ) := CuspForm (Gamma1 N) (wt m)

/-- Fricke transform. Our slash includes the determinant to power weight minus one. -/
def fricke (m N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[wt m] toReal (W N)

/-- A convenient way to say "trace to Γ₁(K) is zero": some nonempty finite
sum of translates under this group vanishes. -/
def TraceZero (m K : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (γ : Fin r → SL(2, ℤ)), (∀ i, γ i ∈ Gamma1 K) ∧
    ∑ i, f ∣[wt m] γ i = 0

/-- New subspace via the two trace kernels. -/
def IsNew (m N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N →
    TraceZero m (N / p) f ∧ TraceZero m (N / p) (fricke m N f)

/-- Nebentypus. -/
def HasCharacter (m : ℕ) {N : ℕ} (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[wt m] γ = ε (γ 1 1) • f

/-- Eigenform condition for all the Hecke operators, stated for normalized
forms via q-expansion. -/
def Hecke (m : ℕ) {N : ℕ} (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop :=
  ∀ t n : ℕ, 0 < t → 0 < n → a t * a n =
    ∑ d ∈ (t.gcd n).divisors, (d : ℂ)^(m+1) * ε d * a (t / d * (n / d))

/-- Normalized holomorphic cuspidal newform of weight m+2,
arbitrary level and nebentypus. -/
structure Newform (m : ℕ) where
  level : ℕ
  positive : 0 < level
  form : Forms m level
  eps : DirichletCharacter ℂ level
  normalized : coeff form 1 = 1
  diamond : HasCharacter m form eps
  hecke : Hecke m eps (coeff form)
  isNew : IsNew m level form

variable {m N : ℕ}

namespace Newform

instance (f : Newform m) : NeZero f.level := ⟨f.positive.ne'⟩
instance : CoeFun (Newform m) (fun _ => ℍ → ℂ) := ⟨fun f => f.form⟩

/-- Coefficients. -/
abbrev a (f : Newform m) : ℕ → ℂ := coeff f

/-- Galois action by transport on coefficients. -/
def gal (σ : Gal(ℂ/ℚ)) (f : Newform m) : Newform m :=
  letI : Nonempty (Newform m) := ⟨f⟩
  Classical.epsilon fun g => g.level = f.level ∧ ∀ n, g.a n = σ (f.a n)

/-- Coefficient conjugate. -/
def bar (f : Newform m) : Newform m := gal Modular.Newform.conjQ f

end Newform

open Filter

/-- Respecting all linear slash relations. -/
def CarriesRelations (m : ℕ) (σ : Gal(ℂ/ℚ)) (f g : ℍ → ℂ) : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℂ) (A : Fin n → G), (∀ i, 0 < (A i).det.val) →
    (∑ i, b i • (f ∣[wt m] toReal (A i))) = 0 →
    (∑ i, σ (b i) • (g ∣[wt m] toReal (A i))) = 0

/-- Main facts from newform theory. -/
class Theory : Prop where
  a_injective {m : ℕ} : Function.Injective (@Newform.a m)
  strong {m : ℕ} (f g : Newform m) :
    (∀ᶠ p : ℕ in atTop, p.Prime → f.a p = g.a p ∧ f.eps p = g.eps p) → f = g
  finite (m N : ℕ) : {f : Newform m | f.level = N}.Finite
  gal_level {m : ℕ} (σ : Gal(ℂ/ℚ)) (f : Newform m) : (f.gal σ).level = f.level
  gal_a {m : ℕ} (σ : Gal(ℂ/ℚ)) (f : Newform m) (n : ℕ) : (f.gal σ).a n = σ (f.a n)
  gal_eps {m : ℕ} (σ : Gal(ℂ/ℚ)) (f : Newform m) (d : ℤ) : (f.gal σ).eps d = σ (f.eps d)
  algebraic {m : ℕ} (f : Newform m) (n : ℕ) : f.a n ∈ qbar
  gal_bar {m : ℕ} (σ : Gal(ℂ/ℚ)) (f : Newform m) : f.bar.gal σ = (f.gal σ).bar
  conjugate {m : ℕ} (f : Newform m) {p : ℕ} (hp : p.Prime) (good : ¬p ∣ f.level) :
    conj (f.a p) = (f.eps p)⁻¹ * f.a p
  fricke_line {m : ℕ} (f : Newform m) :
    ∃ a : ℂ, a ≠ 0 ∧ fricke m f.level f = a • (f.bar : ℍ → ℂ)
  containment {m N : ℕ} [NeZero N] (σ : Gal(ℂ/ℚ)) (f : Newform m) (g : Forms m N) :
    CarriesRelations m σ f g → ∃ a : ℂ, ⇑g = a • (f.gal σ : ℍ → ℂ)

/-- Level-one twist exclusion (we use both trace and determinant agreement). -/
def LevelOneTwist : Prop :=
  ∀ {m : ℕ} (f g : Newform m), f.level = 1 → g.level = 1 →
    ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
    (∀ᶠ p : ℕ in atTop, p.Prime → g.a p = χ p * f.a p ∧ χ p ^ 2 = 1) →
    f = g ∧ χ = 1

/-! ### Basics -/

def coeffLinear (m N n : ℕ) : Forms m N →ₗ[ℂ] ℂ := qLinear one_pos (one_period N) n

theorem coeffLinear_apply (f : Forms m N) (n : ℕ) :
    coeffLinear m N n f = coeff f n := rfl

theorem coeff_zero (f : Forms m N) : coeff f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos (one_period N)

theorem coeff_ext {f g : Forms m N} (h : ∀ n, 0 < n → coeff f n = coeff g n) : f = g := by
  apply q_ext one_pos (one_period N)
  rintro (_ | n)
  · exact (coeff_zero f).trans (coeff_zero g).symm
  · exact h _ (Nat.succ_pos n)

theorem HasCharacter.unique {f : ℍ → ℂ} {ε ε' : DirichletCharacter ℂ N}
    (h : HasCharacter m f ε) (hf : f ≠ 0) (h' : HasCharacter m f ε') : ε = ε' := by
  ext u
  obtain ⟨γ, hγ, e⟩ := diamond_lift (u : ZMod N) u.isUnit
  apply smul_left_injective ℂ hf
  rw [← e]
  exact (h γ hγ).symm.trans (h' γ hγ)

namespace Newform
open Function.Periodic

variable (f : Newform m)

theorem a_zero : f.a 0 = 0 := coeff_zero _
theorem a_one : f.a 1 = 1 := f.normalized

theorem hasSum (z : ℍ) : HasSum (fun n : ℕ => f.a n * qParam 1 z ^ n) (f z) :=
  qSum one_pos (one_period _) f.form z

theorem ne_zero : (f : ℍ → ℂ) ≠ 0 := by
  intro h
  have : coeff f 1 = 0 := by rw [h, coeff, qExpansion_zero, map_zero]
  exact one_ne_zero (f.normalized.symm.trans this)

theorem ext {f g : Newform m} (hl : f.level = g.level)
    (he : ∀ n, 0 < n → f.a n = g.a n) : f = g := by
  have h := f.diamond
  have h' := g.diamond
  have hf := f.ne_zero
  rcases f with ⟨N, hN, f, ε, _⟩
  rcases g with ⟨M, hM, g, ε', _⟩
  change N = M at hl
  subst M
  have : f = g := coeff_ext he
  subst g
  have : ε = ε' := h.unique hf h'
  subst ε'
  rfl

theorem prime_coeff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    f.a p * f.a n =
      f.a (p * n) + (p : ℂ)^(m+1) * f.eps p * (if p ∣ n then f.a (n/p) else 0) := by
  obtain rfl|hn := Nat.eq_zero_or_pos n
  · simp [a_zero]
  exact (f.hecke p n hp.pos hn).trans
    (heckeCoeff_prime (fun d => (d : ℂ)^(m+1) * f.eps d) f.a (by simp) hp n)

theorem ppow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    f.a (p^(r+2)) = f.a p * f.a (p^(r+1)) - (p : ℂ)^(m+1) * f.eps p * f.a (p^r) := by
  rw [pow_succ', prime_coeff _ hp, ite_eq_left (dvd_pow_self _ (Nat.succ_ne_zero _))]
  rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos, add_sub_cancel_right]

theorem eps_ne_zero {p : ℕ} (hp : p.Prime) (good : ¬p ∣ f.level) : f.eps p ≠ 0 := by
  rwa [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]

theorem eps_conj (u : ZMod f.level) : conj (f.eps u) = (f.eps u)⁻¹ := by
  change star _ = _
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]

open Theory

variable [Theory] (σ σ' : Gal(ℂ/ℚ))

theorem gal_one : f.gal 1 = f :=
  a_injective (funext (gal_a 1 f))

theorem gal_mul : f.gal (σ * σ') = (f.gal σ').gal σ := by
  apply a_injective
  funext n
  rw [gal_a, gal_a, gal_a, AlgEquiv.mul_apply]

theorem finite_gal : (Set.range fun σ => f.gal σ).Finite :=
  (finite m f.level).subset <| Set.range_subset_iff.mpr fun σ => gal_level σ f

theorem bar_a (n : ℕ) : f.bar.a n = conj (f.a n) := gal_a _ f n

theorem bar_level : f.bar.level = f.level := gal_level _ f

theorem bar_bar : f.bar.bar = f := by
  apply a_injective
  funext n
  rw [bar_a, bar_a, starRingEnd_self_apply]

theorem bar_apply {z w : ℍ} (h : (w : ℂ) = -conj (z : ℂ)) :
    f.bar w = conj (f z) := by
  have qw : qParam 1 w = conj (qParam 1 z) := by
    simp [h, qParam, ← Complex.exp_conj, map_ofNat]
  refine (f.bar.hasSum w).unique ?_
  simp_rw [bar_a, qw, ← map_pow, ← map_mul]
  rw [Complex.hasSum_conj, starRingEnd_self_apply]
  exact f.hasSum z

end Newform

/-! ### Weight two -/

theorem hecke_zero {ε : DirichletCharacter ℂ N} {a : ℕ → ℂ} :
    Hecke 0 ε a ↔ Modular.Hecke ε a := by
  simp [Hecke, Modular.Hecke]

/-- Equivalence with the definition used in weight two.
This conversion (both ways) definitionally preserves level,
form and character, hence also coefficients. -/
def two : Newform 0 ≃ Modular.Newform where
  toFun f := ⟨f.level, f.positive, f.form, f.eps, f.normalized, f.diamond,
    hecke_zero.mp f.hecke, f.isNew⟩
  invFun f := ⟨f.level, f.positive, f.form, f.eps, f.normalized, f.diamond,
    hecke_zero.mpr f.hecke, f.isNew⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Theory

theorem gal_two [Theory] (σ : Gal(ℂ/ℚ)) (f : Newform 0) :
    (two f).gal σ = two (f.gal σ) := by
  let P (g : Modular.Newform) :=
    (two f).level = g.level ∧ ∀ n, σ ((two f).a n) = g.a n
  have h : P ((two f).gal σ) := by
    apply Classical.epsilon_spec (p := P)
    exact ⟨two (f.gal σ), (gal_level σ f).symm, fun n => (gal_a σ f n).symm⟩
  exact Modular.Newform.ext (h.1.symm.trans (gal_level σ f).symm)
    (fun n _ => (h.2 n).symm.trans (gal_a σ f n).symm)

theorem bar_two [Theory] (f : Newform 0) : (two f).bar = two f.bar :=
  gal_two _ f

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

/-- Galois Betti planes, in the weight-two elementary period notation.
Used also with `Weight.two` as the input in weight two for cor:C-forms. -/
def PeriodsGal : Prop :=
  ∀ (σ : Gal(ℂ/ℚ)) (f : Newform), ∃ a b : ℂ, ∀ γ ∈ Gamma1 f.level,
    σ (f.period γ) =
      a * (f.gal σ).period γ + b * conj ((f.gal σ).bar.period γ)

end OAI.NumberTheory.Transcendence.MixedTate.Modular
