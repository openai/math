module

public import Mathlib.Topology.Sets.Opens
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import OAI.NumberTheory.Transcendence.Geo.An.HolRing

/-!
# The ring of holomorphic functions on an open set

We use bundled functions, with domain the subtype. `HolFunc.fn` extends by
zero outside to allow talking easily about analyticity. We are especially
interested in open disks in ℂ.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic functions as a subalgebra of all functions. -/
def holFuncSubalgebra (U : Opens E) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ g : E → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z : U, g z = f z)}
  add_mem' := by
    rintro f g ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    exact ⟨p + q, hp.add hq, fun z => by simp [hp', hq']⟩
  mul_mem' := by
    rintro f g ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    exact ⟨p * q, hp.mul hq, fun z => by simp [hp', hq']⟩
  algebraMap_mem' := fun x => ⟨fun _ => x, analyticOnNhd_const, fun _ => rfl⟩

/-- Holomorphic functions on `U`. -/
def HolFunc (U : Opens E) := ↥(holFuncSubalgebra U)

namespace HolFunc

variable {U : Opens E}

instance : FunLike (HolFunc U) U ℂ where
  coe f := f.val
  coe_injective := fun _ _ => Subtype.ext

@[ext] lemma ext {f g : HolFunc U} (h : ∀ z : U, f z = g z) : f = g :=
  DFunLike.ext _ _ h

instance : CommRing (HolFunc U) := inferInstanceAs (CommRing ↥(holFuncSubalgebra U))
instance : Algebra ℂ (HolFunc U) := inferInstanceAs (Algebra ℂ ↥(holFuncSubalgebra U))

/-- Evaluation homomorphism. -/
def eval (z : U) : HolFunc U →ₐ[ℂ] ℂ where
  toFun f := f z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma eval_apply (z : U) (f : HolFunc U) : eval z f = f z := rfl

@[simp] lemma algebraMap_apply (a : ℂ) (z : U) :
    (algebraMap ℂ (HolFunc U) a) z = a := rfl

@[simp] lemma zero_apply (z : U) : (0 : HolFunc U) z = 0 := rfl
@[simp] lemma one_apply (z : U) : (1 : HolFunc U) z = 1 := rfl

variable (f g : HolFunc U) (z : U)
@[simp] lemma add_apply : (f + g) z = f z + g z := rfl
@[simp] lemma mul_apply : (f * g) z = f z * g z := rfl
@[simp] lemma sub_apply : (f - g) z = f z - g z := rfl
@[simp] lemma neg_apply : (-f) z = -f z := rfl
@[simp] lemma smul_apply (c : ℂ) : (c • f) z = c * f z := rfl
@[simp] lemma pow_apply (n : ℕ) : (f ^ n) z = f z ^ n := map_pow (eval z) f n
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (p : ι → HolFunc U) :
    (∑ i ∈ s, p i) z = ∑ i ∈ s, p i z := map_sum (eval z) p s
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (p : ι → HolFunc U) :
    (∏ i ∈ s, p i) z = ∏ i ∈ s, p i z := map_prod (eval z) p s

open Classical in
/-- Extension by zero to the ambient space, useful for talking about
analyticity and derivatives. -/
def fn (x : E) : ℂ := if h : x ∈ U then f ⟨x, h⟩ else 0

lemma fn_of_mem {x : E} (hx : x ∈ U) : f.fn x = f ⟨x, hx⟩ := dite_eq_left hx
@[simp] lemma fn_coe : f.fn z = f z := fn_of_mem _ z.prop

omit [NormedSpace ℂ E] in
lemma eventuallyEq {p q : E → ℂ} (h : ∀ w : U, p w = q w) :
    p =ᶠ[𝓝 (z : E)] q :=
  (U.isOpen.eventually_mem z.prop).mono fun w hw => h ⟨w, hw⟩

lemma analyticAt : AnalyticAt ℂ f.fn z := by
  obtain ⟨p, hp, hp'⟩ := f.property
  exact (hp z z.prop).congr (eventuallyEq z fun w => (hp' w).trans (f.fn_coe w).symm)

lemma analyticOnNhd : AnalyticOnNhd ℂ f.fn U := fun x hx => analyticAt _ ⟨x, hx⟩

lemma continuous : Continuous f := by
  exact (continuousOn_iff_continuous_domRestrict.mp f.analyticOnNhd.continuousOn).congr
    fun z => f.fn_coe z

lemma event_algebraMap (c : ℂ) :
    (algebraMap ℂ (HolFunc U) c).fn =ᶠ[𝓝 (z : E)] fun _ => c :=
  eventuallyEq z (by simp)

lemma event_add : (f + g).fn =ᶠ[𝓝 (z : E)] f.fn + g.fn := eventuallyEq z (by simp)
lemma event_mul : (f * g).fn =ᶠ[𝓝 (z : E)] f.fn * g.fn := eventuallyEq z (by simp)

/-- Bundle. -/
def mk (p : E → ℂ) (hp : AnalyticOnNhd ℂ p U) : HolFunc U :=
  ⟨fun w => p w, p, hp, fun _ => rfl⟩

@[simp] lemma mk_apply (p : E → ℂ) (hp : AnalyticOnNhd ℂ p U) :
    mk p hp z = p z := rfl

lemma event_mk (p : E → ℂ) (hp : AnalyticOnNhd ℂ p U) :
    (mk p hp).fn =ᶠ[𝓝 (z : E)] p := eventuallyEq z (by simp)

/-- Pullback along an analytic map. -/
def pull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : Opens F}
    (p : F → E) (hp : AnalyticOnNhd ℂ p V) (h : Set.MapsTo p V U) :
    HolFunc U →ₐ[ℂ] HolFunc V where
  toFun q := ⟨fun w => q ⟨p w, h w.prop⟩,
    q.fn ∘ p, q.analyticOnNhd.comp hp h, fun w => q.fn_of_mem (h w.prop)⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma pull_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : Opens F}
    (p : F → E) (hp : AnalyticOnNhd ℂ p V) (h : Set.MapsTo p V U) (w : V) :
    pull p hp h f w = f ⟨p w, h w.prop⟩ := rfl

def restrict {V : Opens E} (h : V ≤ U) : HolFunc U →ₐ[ℂ] HolFunc V :=
  pull id analyticOnNhd_id h

@[simp] lemma restrict_apply {V : Opens E} (h : V ≤ U) (w : V) :
    restrict h f w = f ⟨w, h w.prop⟩ := rfl

lemma isUnit_iff : IsUnit f ↔ ∀ z, f z ≠ 0 := by
  refine ⟨fun h w => (h.map (eval w)).ne_zero, fun h => ?_⟩
  have hh (x : E) (hx : x ∈ U) : f.fn x ≠ 0 := by rw [fn_of_mem _ hx]; apply h
  exact isUnit_iff_exists_inv.mpr ⟨mk _ (f.analyticOnNhd.inv hh), by ext; simp [h]⟩

lemma eq_of_eventuallyEq (hU : IsPreconnected (U : Set E)) (h : f.fn =ᶠ[𝓝 (z : E)] g.fn) :
    f = g :=
  ext (fun w => by
    simpa using f.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq g.analyticOnNhd
      hU z.prop h w.prop)

instance [Nonempty U] : Nontrivial (HolFunc U) :=
  (eval (Classical.arbitrary U)).toRingHom.domain_nontrivial

lemma isDomain (hU : IsConnected (U : Set E)) : IsDomain (HolFunc U) := by
  have : Nonempty U := hU.nonempty.to_subtype
  have : NoZeroDivisors (HolFunc U) := by
    constructor
    intro p q h
    by_cases hp : ∀ w, p w = 0
    · exact Or.inl (ext hp)
    obtain ⟨w, hw⟩ := not_forall.mp hp
    rw [← fn_coe] at hw
    right
    apply eq_of_eventuallyEq q 0 w hU.2
    have e := event_mul p q w
    rw [h] at e
    filter_upwards [e, (p.analyticAt w).continuousAt.eventually_ne hw,
      eventuallyEq (p := (0 : HolFunc U).fn) (q := fun _ => 0) w (by simp)] with x e hxn hx
    rw [hx] at e ⊢
    exact (mul_eq_zero.mp e.symm).resolve_left hxn
  exact NoZeroDivisors.to_isDomain _

end HolFunc

namespace HolFunc

variable {U : Opens ℂ} (f g : HolFunc U) (z : U)

/-- Tautological function. -/
def X (U : Opens ℂ) : HolFunc U := mk id analyticOnNhd_id

@[simp] lemma X_apply : X U z = z := rfl

lemma event_X : (X U).fn =ᶠ[𝓝 (z : ℂ)] id := eventuallyEq z (by simp)

def derivative : Derivation ℂ (HolFunc U) (HolFunc U) :=
  .mk' {
    toFun := fun p => mk _ p.analyticOnNhd.deriv
    map_add' := fun p q => ext fun w => (event_add p q w).deriv_eq.trans <|
      deriv_add (p.analyticAt w).differentiableAt (q.analyticAt w).differentiableAt
    map_smul' := fun c p => ext fun w => by
      have e : (c • p).fn =ᶠ[𝓝 (w : ℂ)] fun z => c * p.fn z := eventuallyEq w (by simp)
      exact e.deriv_eq.trans (deriv_const_mul _ (p.analyticAt w).differentiableAt)
  } fun p q => ext fun w => by
    change deriv (p * q).fn _ = p w * deriv q.fn w + q w * deriv p.fn w
    rw [(event_mul p q w).deriv_eq, deriv_mul (p.analyticAt w).differentiableAt
      (q.analyticAt w).differentiableAt, fn_coe, fn_coe, add_comm]
    rw [mul_comm _ (q w)]

lemma derivative_apply : derivative f z = deriv f.fn z := rfl

lemma event_derivative : (derivative f).fn =ᶠ[𝓝 (z : ℂ)] deriv f.fn :=
  event_mk _ _ f.analyticOnNhd.deriv

lemma hasDerivAt : HasDerivAt f.fn (derivative f z) z :=
  (f.analyticAt z).differentiableAt.hasDerivAt

@[simp] lemma derivative_X : derivative (X U) = 1 :=
  ext fun w => (event_X w).deriv_eq.trans (deriv_id _)

def taylor : HolFunc U →ₐ[ℂ] PowerSeries ℂ where
  toFun p := taylorSeries z p.fn
  map_add' p q := (taylorSeries_congr (event_add p q z)).trans
    (taylorSeries_add (p.analyticAt z) (q.analyticAt z))
  map_mul' p q := (taylorSeries_congr (event_mul p q z)).trans
    (taylorSeries_mul (p.analyticAt z) (q.analyticAt z))
  map_zero' := by simpa using taylorSeries_congr (event_algebraMap z 0)
  map_one' := by simpa using taylorSeries_congr (event_algebraMap z 1)
  commutes' c := (taylorSeries_congr (event_algebraMap z c)).trans (taylorSeries_const ..)

lemma taylor_apply : taylor z f = taylorSeries z f.fn := rfl

@[simp] lemma constantCoeff_taylor : PowerSeries.constantCoeff (taylor z f) = f z := by
  simp [taylor_apply]

@[simp] lemma taylor_X : taylor z (X U) = PowerSeries.X + PowerSeries.C z.val :=
  (taylorSeries_congr (event_X z)).trans (taylorSeries_id _)

lemma taylor_derivative :
    taylor z (derivative f) = PowerSeries.derivative (taylor z f) :=
  (taylorSeries_congr (event_derivative f z)).trans (taylorSeries_deriv ..)

lemma taylor_injective (h : IsPreconnected (U : Set ℂ)) : Function.Injective (taylor z) :=
  fun p q he => eq_of_eventuallyEq p q z h
    ((taylorSeries_eq_iff (p.analyticAt z) (q.analyticAt z)).mp he)

section poly

variable {R : Type*} [CommSemiring R] (σ : R →+* ℂ)

def poly (U : Opens ℂ) (σ : R →+* ℂ) : Polynomial R →+* HolFunc U :=
  Polynomial.eval₂RingHom ((algebraMap ℂ _).comp σ) (X U)

@[simp] lemma poly_C (a : R) :
    poly U σ (Polynomial.C a) = algebraMap ℂ (HolFunc U) (σ a) :=
  Polynomial.eval₂_C ..

@[simp] lemma poly_X : poly U σ Polynomial.X = X U := Polynomial.eval₂_X ..

lemma map_poly {A : Type*} [CommSemiring A] [Algebra ℂ A] (φ : HolFunc U →ₐ[ℂ] A)
    (p : Polynomial R) :
    φ (poly U σ p) = p.eval₂ ((algebraMap ℂ A).comp σ) (φ (X U)) := by
  have e : (algebraMap ℂ A).comp σ = φ.toRingHom.comp ((algebraMap ℂ (HolFunc U)).comp σ) := by
    ext; simp
  rw [e]
  exact Polynomial.hom_eval₂ ..

@[simp] lemma poly_apply (p : Polynomial R) : poly U σ p z = p.eval₂ σ z :=
  map_poly σ (eval z) p

lemma event_poly (p : Polynomial R) :
    (poly U σ p).fn =ᶠ[𝓝 (z : ℂ)] fun w => (p.map σ).eval w :=
  eventuallyEq z (by simp [Polynomial.eval_map])

lemma taylor_poly (p : Polynomial R) :
    taylor z (poly U σ p) = ((p.map σ).taylor (z : ℂ) : Polynomial ℂ) :=
  (taylorSeries_congr (event_poly z σ p)).trans (taylorSeries_polynomial ..)

lemma derivative_poly (p : Polynomial R) :
    derivative (poly U σ p) = poly U σ (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h h' => simp [h, h']
  | monomial n r =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Polynomial.monomial_mul_X]
      simp only [Polynomial.derivative_mul, map_add, map_mul, Derivation.leibniz,
        ih, Polynomial.derivative_X, poly_X, derivative_X, map_one, smul_eq_mul]
      simp only [mul_comm, add_comm]

lemma poly_mul_eq_zero (hσ : Function.Injective σ) {p : Polynomial R} (hp : p ≠ 0)
    (h : poly U σ p * f = 0) : f = 0 := by
  ext w
  have hne : taylor w (poly U σ p) ≠ 0 := by
    rw [taylor_poly]
    intro e
    apply hp
    apply Polynomial.map_injective σ hσ
    apply Polynomial.taylor_injective (w : ℂ)
    apply Polynomial.coe_injective
    simpa using e
  have : taylor w f = 0 :=
    (mul_eq_zero.mp (show _ by rw [← map_mul, h, map_zero])).resolve_left hne
  simpa using congrArg PowerSeries.constantCoeff this

lemma poly_injective [Nonempty U] (hσ : Function.Injective σ) :
    Function.Injective (poly U σ) := by
  intro p q h
  apply Polynomial.map_injective σ hσ
  apply Polynomial.taylor_injective (Classical.arbitrary U : ℂ)
  apply Polynomial.coe_injective
  rw [← taylor_poly, ← taylor_poly, h]

end poly

open Analytic Analytic.HolRing

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  [CommRing B] [Algebra ℂ B] [HolRing B]

lemma analyticAt_fn_single (v : Unit → ℂ) (h : v () ∈ U) :
    AnalyticAt ℂ (fun w : Unit → ℂ => f.fn (w ())) v :=
  AnalyticAt.comp (f := fun w : Unit → ℂ => w ()) (g := f.fn) (x := v)
    (f.analyticOnNhd _ h) (analyticAt_coord ())
private lemma holEval_congr {p q : (Unit → ℂ) → ℂ} (x : A) (hx : value x ∈ U)
    (h : ∀ w, w () ∈ U → p w = q w) :
    op p (fun _ => x) = op q (fun _ => x) := by
  apply op_congr
  exact ((continuous_apply ()).continuousAt.eventually
    (U.isOpen.eventually_mem hx)).mono h

/-- Evaluation in a holomorphic ring. -/
def holEval (x : A) (hx : value x ∈ U) : HolFunc U →ₐ[ℂ] A where
  toFun p := op (fun w => p.fn (w ())) (fun _ => x)
  map_zero' := by
    rw [← map_zero (algebraMap ℂ A), ← op_const 0 (fun _ : Unit => x)]
    exact holEval_congr x hx (by intros; rw [fn_of_mem _ ‹_›]; rfl)
  map_one' := by
    rw [← map_one (algebraMap ℂ A), ← op_const 1 (fun _ : Unit => x)]
    exact holEval_congr x hx (by intros; rw [fn_of_mem _ ‹_›]; rfl)
  commutes' c := by
    rw [← op_const c (fun _ : Unit => x)]
    exact holEval_congr x hx (by intros; rw [fn_of_mem _ ‹_›]; rfl)
  map_add' p q := by
    rw [← op_add] <;> try exact analyticAt_fn_single _ _ hx
    exact holEval_congr x hx fun w h => by simp [fn_of_mem _ h]
  map_mul' p q := by
    rw [← op_mul] <;> try exact analyticAt_fn_single _ _ hx
    exact holEval_congr x hx fun w h => by simp [fn_of_mem _ h]

lemma holEval_apply (x : A) (hx : value x ∈ U) :
    holEval x hx f = op (fun w => f.fn (w ())) (fun _ => x) := rfl

@[simp] lemma holEval_X (x : A) (hx : value x ∈ U) :
    holEval x hx (X U) = x := by
  rw [holEval_apply]
  refine Eq.trans ?_ (op_coord () (fun _ => x))
  exact holEval_congr x hx (fun w h => fn_of_mem _ h)

@[simp] lemma value_holEval (x : A) (hx : value x ∈ U) :
    value (holEval x hx f) = f ⟨value x, hx⟩ := by
  rw [holEval_apply, value_op]
  · exact fn_of_mem _ hx
  · exact analyticAt_fn_single _ _ hx

lemma map_holEval (φ : HolRing.Hom A B) (x : A) (y : B)
    (hx : value x ∈ U) (hy : value y ∈ U) (h : φ x = y) :
    φ (holEval x hx f) = holEval y hy f := by
  rw [holEval_apply, holEval_apply, φ.map_op]
  simp only [h]

end HolFunc
end OAI.NumberTheory.Transcendence
