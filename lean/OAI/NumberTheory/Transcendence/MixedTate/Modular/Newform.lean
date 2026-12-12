module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.LSeries.Basic
public import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.SL

/-!
# Newforms

Definitions for the weight-two modular L-values in Papers 4 and 6,
and the interfaces for elementary newform theory used here.

We use Mathlib's `CuspForm`, the Hecke eigenform condition in its
q-expansion formulation (all Hecke operators and diamonds) and the
trace kernel formulation of the new subspace.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

abbrev Forms (N : ℕ) := CuspForm (Gamma1 N) 2

/-- Coefficients using width one. -/
def coeff (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

abbrev G := GL (Fin 2) ℚ
abbrev toReal : G →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

/-- Rational matrix if invertible; one otherwise. -/
def gl (m : Matrix (Fin 2) (Fin 2) ℚ) : G :=
  if h : m.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero m h else 1

def W (N : ℕ) : G := gl !![0, -1; N, 0]

/-- Fricke transform at level `N`: the slash includes determinant. -/
def fricke (N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[(2:ℤ)] toReal (W N)

/-- A convenient way to say "trace to Γ₁(K) is zero": some nonempty finite
sum of translates under this group vanishes. (One can take coset representatives
for the level of `f`.) -/
def TraceZero (K : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (γ : Fin r → SL(2, ℤ)), (∀ i, γ i ∈ Gamma1 K) ∧
    ∑ i, f ∣[(2:ℤ)] γ i = 0

/-- New subspace via the two trace kernels at each prime dividing the level. -/
def IsNew (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N →
    TraceZero (N / p) f ∧ TraceZero (N / p) (fricke N f)

/-- Diamond eigenform. -/
def HasCharacter {N : ℕ} (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[(2:ℤ)] γ = ε (γ 1 1) • f

/-- Eigenform condition for all the Hecke operators, stated for normalized
forms via q-expansion. -/
def Hecke {N : ℕ} (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
    ∑ d ∈ (m.gcd n).divisors, (d : ℂ) * ε d * a (m / d * (n / d))

/-- Normalized cuspidal weight-two newform (arbitrary level and nebentypus).
We include all, not orbit representatives. -/
structure Newform where
  level : ℕ
  positive : 0 < level
  form : Forms level
  eps : DirichletCharacter ℂ level
  normalized : coeff form 1 = 1
  diamond : HasCharacter form eps
  hecke : Hecke eps (coeff form)
  isNew : IsNew level form

namespace Newform

instance (f : Newform) : NeZero f.level := ⟨f.positive.ne'⟩
instance : CoeFun Newform (fun _ => ℍ → ℂ) := ⟨fun f => f.form⟩

/-- Coefficients. -/
abbrev a (f : Newform) : ℕ → ℂ := coeff f

/-- Value at an integer in the absolutely convergent range (`n ≥ 2`).
Classical, not unitary, normalization. -/
def L (f : Newform) (n : ℕ) : ℂ := LSeries f.a n

/-- Root number via the Fricke scalar. -/
def w (f : Newform) : ℂ := -coeff (fricke f.level f) 1

/-- Relation defining coefficient orbits. -/
def Related (f g : Newform) : Prop :=
  f.level = g.level ∧ ∃ σ : Gal(ℂ/ℚ), ∀ n, σ (f.a n) = g.a n

/-- Galois action, characterized by `GaloisTheory.gal_a` and injectivity of
q-expansion on newforms. -/
def gal (σ : Gal(ℂ/ℚ)) (f : Newform) : Newform :=
  letI : Nonempty Newform := ⟨f⟩
  Classical.epsilon fun g => f.level = g.level ∧ ∀ n, σ (f.a n) = g.a n

abbrev conjQ : Gal(ℂ/ℚ) := Complex.conjAe.restrictScalars ℚ

/-- Coefficient conjugate. -/
def bar (f : Newform) : Newform := gal conjQ f

def setoid : Setoid Newform where
  r := Related
  iseqv := by
    refine ⟨fun f => ⟨rfl, 1, fun _ => rfl⟩, ?_, ?_⟩
    · rintro f g ⟨l, σ, e⟩
      exact ⟨l.symm, σ.symm, fun n => by rw [← e, σ.symm_apply_apply]⟩
    · rintro f g h ⟨l, σ, e⟩ ⟨l', σ', e'⟩
      exact ⟨l.trans l', σ' * σ, fun n => by rw [AlgEquiv.mul_apply, e, e']⟩

end Newform

/-- A coefficient orbit. -/
def Orbit := Quotient Newform.setoid
def Newform.orbit (f : Newform) : Orbit := Quotient.mk _ f

theorem orbit_eq {f g : Newform} : f.orbit = g.orbit ↔ f.Related g :=
  ⟨Quotient.exact, @Quotient.sound _ Newform.setoid f g⟩

/-- The type of embeddings, realized as forms in the orbit. -/
@[ext] structure Orbit.Member (O : Orbit) where
  val : Newform
  property : val.orbit = O

instance : CoeSort Orbit Type := ⟨Orbit.Member⟩

namespace Orbit

variable (O : Orbit)

def rep : O := ⟨Quotient.out O, Quotient.out_eq O⟩

instance : Nonempty O := ⟨O.rep⟩

def level : ℕ := Quotient.lift (s := Newform.setoid) Newform.level (fun _ _ h => h.1) O

variable {O}

@[simp] theorem level_orbit (f : Newform) : f.orbit.level = f.level := rfl

theorem level_eq (f : O) : f.val.level = O.level :=
  (level_orbit f.val).symm.trans (congrArg level f.property)

instance : NeZero O.level := by
  rw [← level_eq O.rep]
  infer_instance

end Orbit

/-! ### Interfaces -/

class GaloisTheory : Prop where
  /-- Equality as functions or of the q-expansions suffices, without a level condition. -/
  a_injective : Function.Injective Newform.a
  level_ge_two (f : Newform) : 2 ≤ f.level
  gal_level (σ : Gal(ℂ/ℚ)) (f : Newform) : (f.gal σ).level = f.level
  gal_a (σ : Gal(ℂ/ℚ)) (f : Newform) (n : ℕ) : (f.gal σ).a n = σ (f.a n)
  gal_eps (σ : Gal(ℂ/ℚ)) (f : Newform) (d : ℤ) : (f.gal σ).eps d = σ (f.eps d)
  algebraic (f : Newform) (n : ℕ) : f.a n ∈ qbar

namespace Newform
open GaloisTheory

variable [GaloisTheory] (σ σ' : Gal(ℂ/ℚ)) (f : Newform)

theorem gal_orbit : (f.gal σ).orbit = f.orbit :=
  (orbit_eq.mpr ⟨(gal_level σ f).symm, σ, fun n => (gal_a σ f n).symm⟩).symm

theorem gal_mul : f.gal (σ * σ') = (f.gal σ').gal σ := by
  apply a_injective
  funext n
  rw [gal_a, gal_a, gal_a, AlgEquiv.mul_apply]

theorem gal_one : f.gal 1 = f :=
  a_injective (funext (gal_a 1 f))

theorem bar_a (n : ℕ) : f.bar.a n = conj (f.a n) := gal_a _ f n

theorem bar_bar : f.bar.bar = f := by
  apply a_injective
  funext n
  rw [bar_a, bar_a, starRingEnd_self_apply]

theorem bar_L (n : ℕ) : f.bar.L n = conj (f.L n) := by
  simp only [L, LSeries, LSeries.term, bar_a, Complex.conj_tsum, apply_ite (starRingEnd ℂ),
    map_zero, Complex.cpow_natCast, map_div₀, map_pow, map_natCast]

end Newform

namespace Orbit

variable (O : Orbit)

/-- Galois action on an orbit. -/
def gal (σ : Gal(ℂ/ℚ)) : Equiv.Perm O :=
  Classical.epsilon fun g => ∀ f, (g f).val = f.val.gal σ

def bar : Equiv.Perm O := O.gal Newform.conjQ

variable [GaloisTheory] (σ σ' : Gal(ℂ/ℚ))

theorem gal_val (f : O) : (O.gal σ f).val = f.val.gal σ := by
  refine Classical.epsilon_spec (p := fun g : Equiv.Perm O =>
    ∀ f, (g f).val = f.val.gal σ) ?_ f
  let g (σ : Gal(ℂ/ℚ)) (f : O) : O :=
    ⟨f.val.gal σ, (f.val.gal_orbit σ).trans f.property⟩
  have h (σ σ' : Gal(ℂ/ℚ)) (h : σ' * σ = 1) (f : O) : g σ' (g σ f) = f := by
    apply Member.ext
    change (f.val.gal σ).gal σ' = _
    rw [← Newform.gal_mul, h, Newform.gal_one]
  exact ⟨⟨g σ, g σ⁻¹, h _ _ (inv_mul_cancel _), h _ _ (mul_inv_cancel _)⟩, fun _ => rfl⟩

theorem bar_val (f : O) : (O.bar f).val = f.val.bar := gal_val O _ f

theorem bar_bar (f : O) : O.bar (O.bar f) = f := by
  apply Member.ext
  rw [bar_val, bar_val, Newform.bar_bar]

theorem gal_mul (f : O) : O.gal (σ * σ') f = O.gal σ (O.gal σ' f) := by
  apply Member.ext
  rw [gal_val, gal_val, gal_val, Newform.gal_mul]

theorem gal_one (f : O) : O.gal 1 f = f := by
  apply Member.ext
  rw [gal_val, Newform.gal_one]

theorem transitive (f g : O) : ∃ σ : Gal(ℂ/ℚ), O.gal σ f = g := by
  obtain ⟨-, σ, h⟩ := orbit_eq.mp (f.property.trans g.property.symm)
  refine ⟨σ, Member.ext ?_⟩
  rw [gal_val]
  exact GaloisTheory.a_injective (funext fun n => (GaloisTheory.gal_a σ f.val n).trans (h n))

end Orbit

class FrickeTheory : Prop where
  w_ne_zero (f : Newform) : f.w ≠ 0
  w_alg (f : Newform) : f.w ∈ qbar
  scalar (f : Newform) : fricke f.level f = (-f.w) • (f.bar : ℍ → ℂ)
  transform (f : Newform) (z : ℍ) :
    f (ofComplex (-1 / (f.level * (z : ℂ)))) = -f.w * f.level * (z : ℂ)^2 * f.bar z
  gal_bar (σ : Gal(ℂ/ℚ)) (f : Newform) : f.bar.gal σ = (f.gal σ).bar
  gal_w (σ : Gal(ℂ/ℚ)) (f : Newform) (u : ℕ)
    (hu : ∀ z : ℂ, z ^ f.level = 1 → σ z = z ^ u) :
    σ f.w = ((f.gal σ).eps u)⁻¹ * (f.gal σ).w

/-! ### Eichler integrals at cusps -/

open Filter Topology

namespace Newform

/-- Primitive of τ f, zero at infinity, for τ = 2πi. -/
def eichler (f : Newform) (z : ℂ) : ℂ :=
  ∑' d : ℕ, f.a d / d * Complex.exp (2 * Real.pi * Complex.I * z * d)

/-- Modular symbol, from infinity to `r/M`. -/
def J (f : Newform) {M : ℕ} (r : ZMod M) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun y => f.eichler (r.val / (M : ℂ) + y * Complex.I))

/-- Integral of `2πi f dz` on the path from i to γ i in ℍ. -/
def period (f : Newform) (γ : SL(2, ℤ)) : ℂ :=
  f.eichler ((γ • I : ℍ) : ℂ) - f.eichler I

end Newform

class EichlerTheory : Prop where
  summable (f : Newform) {z : ℂ} (hz : 0 < z.im) :
    Summable fun d : ℕ => f.a d / d * Complex.exp (2 * Real.pi * Complex.I * z * d)
  deriv (f : Newform) (z : ℍ) :
    HasDerivAt f.eichler (2 * Real.pi * Complex.I * f z) z
  infinity (f : Newform) : Tendsto (fun z : ℍ => f.eichler z) atImInfty (𝓝 0)
  cusp (f : Newform) {M : ℕ} [NeZero M] (a : ℤ) :
    Tendsto (fun y : ℝ => f.eichler (a / (M : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (f.J (a : ZMod M)))

/-! ### Basic q-expansion API -/

open Function.Periodic ModularFormClass

section Expansion

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ}

theorem qSum (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (f : CuspForm Γ k) (z : ℍ) :
    HasSum (fun m : ℕ => (qExpansion h f).coeff m * qParam h z ^ m) (f z) :=
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  hasSum_qExpansion hh (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (holo f) (bdd_at_infty f) z

def qLinear [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (n : ℕ) :
    CuspForm Γ k →ₗ[ℂ] ℂ where
  toFun f := (qExpansion h f).coeff n
  map_add' f g := by rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ, map_add]
  map_smul' z f := by
    change (qExpansion h (z • (f : ℍ → ℂ))).coeff n = z • _
    rw [ModularForm.qExpansion_smul hh hΓ, map_smul]

theorem q_ext (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {f g : CuspForm Γ k}
    (he : ∀ m, (qExpansion h f).coeff m = (qExpansion h g).coeff m) : f = g := by
  refine CuspForm.ext (fun z => (qSum hh hΓ f z).unique ?_)
  simp_rw [he]
  exact qSum hh hΓ g z

end Expansion

theorem one_period (N : ℕ) :
    1 ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

def coeffLinear (N n : ℕ) : Forms N →ₗ[ℂ] ℂ := qLinear one_pos (one_period N) n

variable {N : ℕ}

theorem coeff_zero (f : Forms N) : coeff f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos (one_period N)

theorem coeff_ext {f g : Forms N} (he : ∀ n, 0 < n → coeff f n = coeff g n) : f = g := by
  apply q_ext one_pos (one_period N)
  rintro (_ | n)
  · exact (coeff_zero f).trans (coeff_zero g).symm
  · exact he _ (Nat.succ_pos n)

namespace Newform

theorem a_zero (f : Newform) : f.a 0 = 0 := coeff_zero _
theorem a_one (f : Newform) : f.a 1 = 1 := f.normalized

theorem hasSum (f : Newform) (z : ℍ) :
    HasSum (fun m : ℕ => f.a m * qParam 1 z ^ m) (f z) :=
  qSum one_pos (one_period _) f.form z

theorem ne_zero (f : Newform) : (f : ℍ → ℂ) ≠ 0 := by
  intro h
  have : coeff f 1 = 0 := by rw [h, coeff, qExpansion_zero, map_zero]
  exact one_ne_zero (f.normalized.symm.trans this)

end Newform

/-! ### Uniqueness at a given level -/

open Matrix

theorem diamond_lift (d : ZMod N) (hd : IsUnit d) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ (γ 1 1 : ZMod N) = d := by
  obtain ⟨u, rfl⟩ := hd
  let s : SL(2, ZMod N) := ⟨!![↑u⁻¹, 0; 0, ↑u], by simp⟩
  obtain ⟨γ, hγ⟩ := Elliptic.SL2_surjective_mod N s
  exact ⟨γ, Gamma0_mem.mpr (congrArg (fun t : SL(2, ZMod N) => t 1 0) hγ),
    congrArg (fun t : SL(2, ZMod N) => t 1 1) hγ⟩

theorem HasCharacter.unique {f : ℍ → ℂ} {ε ε' : DirichletCharacter ℂ N} (h : HasCharacter f ε)
    (hf : f ≠ 0) (h' : HasCharacter f ε') : ε = ε' := by
  ext u
  obtain ⟨γ, hγ, e⟩ := diamond_lift (u : ZMod N) u.isUnit
  apply smul_left_injective ℂ hf
  rw [← e]
  exact (h γ hγ).symm.trans (h' γ hγ)

theorem Newform.ext {f g : Newform} (hl : f.level = g.level)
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

/-! ### Linear independence and finiteness -/

/-- Independence via separating Hecke eigenvalues, using just stability of
the relation module. -/
theorem linearIndependent_of_scaling
    {ι α V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (a : ι → α → ℂ) (ha : Function.Injective a)
    (h : ∀ (s : Finset ι) (b : ι → ℂ), ∑ i ∈ s, b i • v i = 0 →
      ∀ t, ∑ i ∈ s, (b i * a i t) • v i = 0) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro b hb
    have aux (j) (hj : j ∈ s) : b j = 0 := by
      have : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨t, ht⟩ := Function.ne_iff.mp (ha.ne this)
      let c k := b k * (a k t - a i t)
      have ci : c i = 0 := by simp [c]
      have hc : ∑ k ∈ insert i s, c k • v k = 0 := by
        simp only [c, mul_sub, sub_smul, Finset.sum_sub_distrib, h _ _ hb]
        simp_rw [mul_comm _ (a i t), mul_smul]
        rw [← Finset.smul_sum, hb, smul_zero, sub_self]
      rw [Finset.sum_insert hi, ci, zero_smul, zero_add] at hc
      exact (mul_eq_zero.mp (ih c hc j hj)).resolve_right (sub_ne_zero.mpr ht)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun k hk => by rw [aux k hk, zero_smul]),
        add_zero] at hb
      exact (smul_eq_zero.mp hb).resolve_right (hv _)
    · exact aux j hj


def coeLinear (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ) :
    CuspForm Γ k →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Stable

variable {ι : Type*} (f : ι → Forms N) (ε : ι → DirichletCharacter ℂ N)
    (s : Finset ι) (b : ι → ℂ) (hb : ∑ i ∈ s, b i • f i = 0)

include hb

theorem sum_coeff_eq_zero (n : ℕ) :
    ∑ i ∈ s, b i * coeff (f i) n = 0 := by
  have h := congrArg (coeffLinear N n) hb
  simp only [map_sum, map_smul, map_zero] at h
  exact h

theorem sum_eps_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i)) (d : ZMod N) :
    ∑ i ∈ s, (b i * ε i d) • f i = 0 := by
  by_cases hd : IsUnit d
  · obtain ⟨γ, hγ, rfl⟩ := diamond_lift d hd
    let L := coeLinear (Gamma1 N) 2
    have linj : Function.Injective L := DFunLike.coe_injective
    apply linj
    have h := congrArg (fun v => L v ∣[(2:ℤ)] γ) hb
    beta_reduce at h
    simp only [map_sum, map_smul, map_zero, SlashAction.sum_slash, SL_smul_slash,
      SlashAction.zero_slash] at h ⊢
    have h' (i) : L (f i) ∣[(2:ℤ)] γ = ε i _ • L (f i) := hε i γ hγ
    simpa only [h', ← mul_smul] using h
  · simp [MulChar.map_nonunit _ hd]

theorem sum_hecke_eq_zero (hε : ∀ i, HasCharacter (f i) (ε i))
    (h : ∀ i, Hecke (ε i) (coeff (f i))) (m : ℕ) :
    ∑ i ∈ s, (b i * coeff (f i) m) • f i = 0 := by
  obtain rfl|hm := Nat.eq_zero_or_pos m
  · simp [coeff_zero]
  refine coeff_ext (fun n hn => ?_)
  change coeffLinear N n _ = coeffLinear N n 0
  simp only [map_sum, map_zero, map_smul]
  change ∑ i ∈ s, b i * coeff (f i) m * coeff (f i) n = 0
  simp only [mul_assoc, fun i => h i m n hm hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  have h' := sum_eps_eq_zero f ε s b hb hε d
  have h'' := sum_coeff_eq_zero f s _ h' (m / d * (n / d))
  rw [← mul_zero (d : ℂ), ← h'', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end Stable

namespace Newform

/-- With a level equality, the same function bundled at that level. -/
def atLevel (f : Newform) (e : f.level = N) : Forms N :=
  Eq.mp (congrArg Forms e) f.form

theorem coe_atLevel (f : Newform) (e : f.level = N) : ⇑(f.atLevel e) = ⇑f := by subst N; rfl

variable {ι : Type*} (f : ι → Newform) (hf : Function.Injective f)
    (e : ∀ i, (f i).level = N)

include hf

theorem linearIndependent_atLevel :
    LinearIndependent ℂ (fun i => (f i).atLevel (e i)) := by
  have aux (g : Newform) (eg : g.level = N) :
      ∃ ε : DirichletCharacter ℂ N, HasCharacter (g.atLevel eg) ε ∧ Hecke ε (coeff (g.atLevel eg)) := by
    subst N
    exact ⟨_, g.diamond, g.hecke⟩
  choose ε hε h using fun i => aux (f i) (e i)
  refine linearIndependent_of_scaling _ ?_ (fun i => coeff ((f i).atLevel (e i))) ?_
    (fun s b hb => sum_hecke_eq_zero _ ε s b hb hε h)
  · exact fun i h => (f i).ne_zero (((f i).coe_atLevel (e i)).symm.trans (congrArg DFunLike.coe h))
  · intro i j h
    refine hf (Newform.ext ((e i).trans (e j).symm) ?_)
    beta_reduce at h
    rw [coe_atLevel, coe_atLevel] at h
    exact fun n _ => congrFun h n

include e

theorem linearIndependent :
    LinearIndependent ℂ (fun i => (f i : ℍ → ℂ)) := by
  have h := (linearIndependent_atLevel f hf e).map' (coeLinear _ _)
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  change LinearIndependent ℂ (fun i => ⇑((f i).atLevel (e i))) at h
  simpa only [coe_atLevel] using h

end Newform

namespace Orbit

theorem val_injective {O : Orbit} : Function.Injective (fun f : O => f.val) :=
  fun _ _ => Member.ext

theorem linearIndependent (O : Orbit) :
    LinearIndependent ℂ (fun f : O => (f.val : ℍ → ℂ)) :=
  Newform.linearIndependent _ val_injective level_eq

theorem finite (O : Orbit) : Finite O :=
  have : FiniteDimensional ℂ (Forms O.level) := Elliptic.finiteDim_CuspForm _ _
  (Newform.linearIndependent_atLevel _ val_injective level_eq).finite

instance (O : Orbit) : Fintype O :=
  have := finite O
  Fintype.ofFinite O

end Orbit

end OAI.NumberTheory.Transcendence.MixedTate.Modular
