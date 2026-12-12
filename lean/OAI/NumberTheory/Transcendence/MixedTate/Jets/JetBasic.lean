module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Jet
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! More algebra of jets. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Jet

open Groups

variable {ι κ : Type} {r s : ℕ}

theorem mk_eq_aeval : mk r = MvPolynomial.aeval (X (ι := ι) r) := by
  ext; simp

@[ext] theorem hom_ext {A : Type} [CommRing A] [Algebra ℂ A]
    {f g : Jet ι r →ₐ[ℂ] A}
    (h : ∀ i, f (X r i) = g (X r i)) : f = g := by
  have : f.comp (mk r) = g.comp (mk r) := by ext i; exact h i
  apply DFunLike.ext
  intro x
  obtain ⟨p,rfl⟩ := mk_surjective r x
  exact DFunLike.congr_fun this p

theorem ker_constant_pow :
    RingHom.ker (constant (ι := ι) (r := r)) ^ (r+1) = ⊥ := by
  have h : RingHom.ker constant ≤ (MvPolynomial.idealOfVars ι ℂ).map (mk r) := by
    intro z hz
    obtain ⟨p,rfl⟩ := mk_surjective r z
    rw [RingHom.mem_ker, constant_mk] at hz
    apply Ideal.mem_map_of_mem
    rw [← pow_one (MvPolynomial.idealOfVars ι ℂ), MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    rw [(d.degree_eq_zero_iff).mp (by omega)]
    exact hz
  refine bot_unique ((Ideal.pow_right_mono h _).trans ?_)
  rw [← Ideal.map_pow, le_bot_iff, Ideal.map_eq_bot_iff_le_ker]
  exact fun p hp => RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp)

theorem pow_eq_zero {z : Jet ι r} (hz : constant z = 0) : z^(r+1) = 0 := by
  have h : z ∈ RingHom.ker constant := hz
  simpa [ker_constant_pow] using Ideal.pow_mem_pow h (r+1)

theorem mul_geom {z u : Jet ι r} (h : constant z * constant u = 1) :
    z * (u * ∑ i ∈ Finset.range (r+1), (1 - z * u)^i) = 1 := by
  have := mul_neg_geom_sum (1 - z * u) (r+1)
  rwa [sub_sub_cancel, pow_eq_zero (by simp [h]), sub_zero, mul_assoc] at this

theorem isUnit_iff {z : Jet ι r} : IsUnit z ↔ constant z ≠ 0 := by
  refine ⟨fun hz => (hz.map constant).ne_zero, fun h => ?_⟩
  exact IsUnit.of_mul_eq_one _ (mul_geom (u := algebraMap ℂ _ (constant z)⁻¹) (by simp [h]))

instance : IsLocalHom (constant (ι := ι) (r := r)) := ⟨fun _ h => isUnit_iff.mpr h.ne_zero⟩

instance : IsLocalRing (Jet ι r) := by
  apply IsLocalRing.of_nonunits_add
  intro x y
  change ¬ IsUnit x → ¬ IsUnit y → ¬ IsUnit (x+y)
  simp only [isUnit_iff, not_not, map_add]
  intro a b
  rw [a,b,zero_add]

theorem mem_maximalIdeal {z : Jet ι r} :
    z ∈ IsLocalRing.maximalIdeal _ ↔ constant z = 0 := by
  change (¬ IsUnit z) ↔ _
  simp [isUnit_iff]

@[simp] theorem trunc_X (h : s ≤ r) (i : ι) : trunc h (X r i) = X s i := rfl

theorem coeff_trunc (h : s ≤ r) {d : ι →₀ ℕ} (hd : d.degree ≤ s) (z : Jet ι r) :
    coeff d (trunc h z) = coeff d z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [trunc_mk, coeff_mk hd, coeff_mk (hd.trans h)]

@[simp] theorem constant_trunc (h : s ≤ r) (z : Jet ι r) : constant (trunc h z) = constant z := by
  rw [← coeff_zero, ← coeff_zero z, coeff_trunc h (by simp)]

theorem constant_zero_injective : Function.Injective (constant (ι := ι) (r := 0)) := by
  intro x y h
  ext d hd
  rwa [d.degree_eq_zero_iff.mp (by omega), coeff_zero, coeff_zero]

@[simp] theorem constant_twist (σ : GalC) (z : Jet ι r) :
    constant (twist σ z) = σ (constant z) := by simpa using coeff_twist 0 σ z

theorem twist_mk (σ : GalC) (p : MvPolynomial ι ℂ) :
    twist σ (mk r p) = mk r (MvPolynomial.map σ.toRingHom p) := rfl

theorem twist_algebraMap (σ : GalC) (c : ℂ) :
    twist σ (algebraMap ℂ (Jet ι r) c) = algebraMap ℂ (Jet ι r) (σ c) := by
  rw [← mk_C, twist_mk]; simp

theorem twist_trunc (σ : GalC) (h : s ≤ r) (z : Jet ι r) :
    twist σ (trunc h z) = trunc h (twist σ z) := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [trunc_mk, twist_mk, twist_mk, trunc_mk]

@[simp] theorem twist_X (σ : GalC) (i : ι) : twist σ (X r i) = X r i := by
  rw [← mk_X, twist_mk]; simp

def eval {A : Type} [CommRing A] [Algebra ℂ A] {I : Ideal A}
    (hI : I ^ (r+1) = ⊥) (x : ι → A) (hx : ∀ i, x i ∈ I) :
    Jet ι r →ₐ[ℂ] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x) (by
    have h : (MvPolynomial.idealOfVars ι ℂ).map (MvPolynomial.aeval x) ≤ I :=
      Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i => by
        change MvPolynomial.aeval x (MvPolynomial.X i) ∈ I
        simpa using hx i
    have := Ideal.pow_right_mono h (r+1)
    rw [hI, ← Ideal.map_pow, le_bot_iff, Ideal.map_eq_bot_iff_le_ker] at this
    exact fun _ hp => this hp)

@[simp] theorem eval_mk {A : Type} [CommRing A] [Algebra ℂ A] {I : Ideal A}
    (hI : I ^ (r+1) = ⊥) (x : ι → A) (hx : ∀ i, x i ∈ I) (p : MvPolynomial ι ℂ) :
    eval hI x hx (mk r p) = MvPolynomial.aeval x p := rfl

def subst (x : ι → Jet κ r) (hx : ∀ i, constant (x i) = 0) :
    Jet ι r →ₐ[ℂ] Jet κ r :=
  eval ker_constant_pow x hx

@[simp] theorem subst_mk (x : ι → Jet κ r) (hx) (p : MvPolynomial ι ℂ) :
    subst x hx (mk r p) = MvPolynomial.aeval x p :=
  eval_mk _ _ _ _

@[simp] theorem subst_X (x : ι → Jet κ r) (hx) (i : ι) :
    subst x hx (X r i) = x i := by rw [← mk_X, subst_mk, MvPolynomial.aeval_X]

theorem twist_algHom (σ : GalC) (f g : Jet ι r →ₐ[ℂ] Jet κ s)
    (h : ∀ i, twist σ (f (X r i)) = g (X r i)) (z : Jet ι r) :
    twist σ (f z) = g (twist σ z) := by
  change twistHom σ (f z) = g (twistHom σ z)
  obtain ⟨p,rfl⟩ := mk_surjective r z
  induction p using MvPolynomial.induction_on with
  | C =>
    rw [mk_C, AlgHom.commutes]
    change twist σ _ = g (twist σ _)
    rw [twist_algebraMap, twist_algebraMap, AlgHom.commutes]
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ i a =>
    have ht : twistHom σ (f (X r i)) = g (twistHom σ (X r i)) :=
      (h i).trans (congrArg g (twist_X _ _).symm)
    simp only [map_mul, mk_X, a, ht]

def rename (f : ι → κ) : Jet ι r →ₐ[ℂ] Jet κ r :=
  subst (fun i => X r (f i)) fun _ => constant_X _

@[simp] theorem rename_X (f : ι → κ) (i : ι) :
    rename f (X r i) = X r (f i) := subst_X ..

theorem twist_rename (f : ι → κ) (σ : GalC) (z : Jet ι r) :
    twist σ (rename f z) = rename f (twist σ z) :=
  twist_algHom σ _ _ (by simp) _

theorem coeff_mul [DecidableEq ι] {d : ι →₀ ℕ} (hd : d.degree ≤ r) (z w : Jet ι r) :
    coeff d (z*w) = ∑ p ∈ Finset.antidiagonal d, coeff p.1 z * coeff p.2 w := by
  obtain ⟨f,rfl⟩ := mk_surjective r z
  obtain ⟨g,rfl⟩ := mk_surjective r w
  rw [← map_mul, coeff_mk hd, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, map_add] at hd
  rw [coeff_mk (by omega), coeff_mk (by omega)]

instance [Finite ι] : Finite (Keys ι r) :=
  Finsupp.finite_of_degree_le _

theorem vec_injective : Function.Injective (vec (ι := ι) (r := r)) :=
  fun _ _ h => ext fun d hd => congrFun h ⟨d,hd⟩

theorem vec_bijective [Finite ι] :
    Function.Bijective (vec (ι := ι) (r := r)) := by
  classical
  have := Fintype.ofFinite (Keys ι r)
  refine ⟨vec_injective, fun x => ⟨mk r (∑ d, MvPolynomial.monomial d.val (x d)), ?_⟩⟩
  funext d
  change coeff d.val _ = _
  rw [coeff_mk d.property, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ ne
    rw [MvPolynomial.coeff_monomial, ite_eq_right (ne ∘ Subtype.ext)]
  · simp

def linearEquiv [Finite ι] : Jet ι r ≃ₗ[ℂ] (Keys ι r → ℂ) :=
  LinearEquiv.ofBijective vec vec_bijective

instance [Finite ι] : Module.Finite ℂ (Jet ι r) :=
  Module.Finite.equiv linearEquiv.symm

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Jet
