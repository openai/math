module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Bundled meromorphic functions

`Mer` is the field of meromorphic functions on ℂ, represented by the unique function
in normal form (`MeromorphicNFAt` at every point). In particular, the value at a pole is zero.
Addition and multiplication automatically remove removable singularities; they need not be
pointwise.

`MerUnits` is the group of nonzero meromorphic functions. It also coerces to functions
`ℂ → ℂ`; it has an integer-valued order function.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands

/-- Meromorphic functions on ℂ, in normal form (zero at poles). -/
structure Mer where
  toFun : ℂ → ℂ
  nf : ∀ z, MeromorphicNFAt toFun z

namespace Mer

instance : CoeFun Mer (fun _ => ℂ → ℂ) := ⟨toFun⟩

@[ext] theorem ext {f g : Mer} (h : ∀ z, f z = g z) : f = g := by
  cases f; cases g; congr; exact funext h

theorem meromorphic (f : Mer) : Meromorphic f := fun z => (f.nf z).meromorphicAt


/-- Identity theorem for bundled meromorphic functions. -/
theorem eq_of_eventuallyEq {f g : Mer} {z : ℂ} (h : f =ᶠ[𝓝[≠] z] g) : f = g := by
  let d := fun x => f x - g x
  have hd : MeromorphicOn d Set.univ := fun x _ => (f.meromorphic x).sub (g.meromorphic x)
  have hz : meromorphicOrderAt d z = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (h.mono fun _ hx => sub_eq_zero.mpr hx)
  ext w
  have hw : meromorphicOrderAt d w = ⊤ := by
    by_contra hn
    exact hd.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ _) (Set.mem_univ _) hn hz
  have h' : f =ᶠ[𝓝[≠] w] g :=
    (meromorphicOrderAt_eq_top_iff.mp hw).mono fun _ hx => sub_eq_zero.mp hx
  exact (((f.nf w).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (g.nf w)).mp h').eq_of_nhds

/-- Normalize a meromorphic function. -/
@[no_expose] def of (f : ℂ → ℂ) (_hf : Meromorphic f) : Mer :=
  ⟨toMeromorphicNFOn f Set.univ,
    fun z => meromorphicNFOn_toMeromorphicNFOn _ _ (Set.mem_univ z)⟩

theorem eventuallyEq_of (f : ℂ → ℂ) (hf : Meromorphic f) (z : ℂ) :
    of f hf =ᶠ[𝓝[≠] z] f :=
  MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (fun w _ => hf w) (Set.mem_univ _)

/-- Agreement extends to values in normal form. -/
theorem apply_eq {f : Mer} {g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝[≠] z] g)
    (hg : MeromorphicNFAt g z) : f z = g z :=
  (((f.nf z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds

theorem of_apply {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ} (hz : MeromorphicNFAt f z) :
    of f hf z = f z :=
  apply_eq (eventuallyEq_of _ _ _) hz

/-- Make a bundled meromorphic function from an entire function. -/
def ofEntire (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) : Mer :=
  ⟨f, fun z => (hf z).meromorphicNFAt⟩

@[simp] theorem ofEntire_apply (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) (z : ℂ) :
    ofEntire f hf z = f z := rfl

def constAux (c : ℂ) : Mer := ofEntire _ fun _ => analyticAt_const (v := c)

instance : Zero Mer := ⟨constAux 0⟩
instance : One Mer := ⟨constAux 1⟩

instance : Add Mer where
  add f g := of (fun z => f z + g z) fun z => (f.meromorphic z).add (g.meromorphic z)

instance : Mul Mer where
  mul f g := of (fun z => f z * g z) fun z => (f.meromorphic z).mul (g.meromorphic z)

instance : Neg Mer where
  neg f := ⟨fun z => -f z, fun z => by
    have he : (fun z => -f z) = (fun _ : ℂ => (-1 : ℂ)) • (f : ℂ → ℂ) := by ext; simp
    rw [he]
    exact (f.nf z).smul_analytic (analyticAt_const (v := -1)) (neg_ne_zero.mpr one_ne_zero)⟩

instance : Inv Mer where
  inv f := ⟨fun z => (f z)⁻¹, fun z => (f.nf z).inv⟩

@[simp] theorem zero_apply (z : ℂ) : (0 : Mer) z = 0 := rfl
@[simp] theorem one_apply (z : ℂ) : (1 : Mer) z = 1 := rfl
@[simp] theorem neg_apply (f : Mer) (z : ℂ) : (-f) z = -f z := rfl
@[simp] theorem inv_apply (f : Mer) (z : ℂ) : f⁻¹ z = (f z)⁻¹ := rfl

theorem eventuallyEq_add (f g : Mer) (z : ℂ) :
    f + g =ᶠ[𝓝[≠] z] fun w => f w + g w := eventuallyEq_of _ _ z

theorem eventuallyEq_mul (f g : Mer) (z : ℂ) :
    f * g =ᶠ[𝓝[≠] z] fun w => f w * g w := eventuallyEq_of _ _ z


theorem order_ne_top {f : Mer} (h : f ≠ 0) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ :=
  fun he => h (eq_of_eventuallyEq (meromorphicOrderAt_eq_top_iff.mp he))

theorem eventually_ne_zero {f : Mer} (h : f ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (f.meromorphic z)).mp (order_ne_top h z)

def germAux (z : ℂ) (f : Mer) : Germ (𝓝[≠] z) ℂ := ↑(f : ℂ → ℂ)

theorem germAux_inj (z : ℂ) : Function.Injective (germAux z) :=
  fun _ _ he => eq_of_eventuallyEq (Germ.coe_eq.mp he)

theorem ga_add (z : ℂ) (f g : Mer) : germAux z (f + g) = germAux z f + germAux z g :=
  Germ.coe_eq.mpr (eventuallyEq_add f g z)

theorem ga_mul (z : ℂ) (f g : Mer) : germAux z (f * g) = germAux z f * germAux z g :=
  Germ.coe_eq.mpr (eventuallyEq_mul f g z)

theorem ga_zero (z : ℂ) : germAux z 0 = 0 := rfl
theorem ga_one (z : ℂ) : germAux z 1 = 1 := rfl
theorem ga_neg (z : ℂ) (f : Mer) : germAux z (-f) = -germAux z f := rfl

instance : Field Mer := Field.ofMinimalAxioms Mer
  (fun a b c => germAux_inj 0 (by simp only [ga_add, add_assoc]))
  (fun a => germAux_inj 0 (by rw [ga_add, ga_zero, zero_add]))
  (fun a => germAux_inj 0 (by rw [ga_add, ga_neg, ga_zero, neg_add_cancel]))
  (fun a b c => germAux_inj 0 (by simp only [ga_mul, mul_assoc]))
  (fun a b => germAux_inj 0 (by rw [ga_mul, ga_mul, mul_comm]))
  (fun a => germAux_inj 0 (by rw [ga_mul, ga_one, one_mul]))
  (fun a h => eq_of_eventuallyEq ((eventuallyEq_mul a _ 0).trans (by
    filter_upwards [eventually_ne_zero h 0] with z hz
    exact mul_inv_cancel₀ hz)))
  (ext fun _ => inv_zero)
  (fun a b c => germAux_inj 0 (by simp only [ga_mul, ga_add, mul_add]))
  ⟨1, 0, fun h => one_ne_zero (α := ℂ) (congrArg (· 0) h)⟩

/-- Germ at a point, on punctured neighborhoods. -/
def germ (z : ℂ) : Mer →+* Germ (𝓝[≠] z) ℂ where
  toFun := germAux z
  map_zero' := rfl
  map_one' := rfl
  map_add' := ga_add z
  map_mul' := ga_mul z

/-- Constants. -/
def const : ℂ →+* Mer where
  toFun := constAux
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := eq_of_eventuallyEq (eventuallyEq_add (constAux a) (constAux b) 0).symm
  map_mul' a b := eq_of_eventuallyEq (eventuallyEq_mul (constAux a) (constAux b) 0).symm

instance : Algebra ℂ Mer := const.toAlgebra

instance : CharZero Mer where
  cast_injective _ _ h := Nat.cast_injective (R := ℂ) (const.injective (by simpa))

@[simp] theorem const_apply (c z : ℂ) : const c z = c := rfl
@[simp] theorem algebraMap_apply (c z : ℂ) : algebraMap ℂ Mer c z = c := rfl

theorem add_apply {f g : Mer} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    (f + g) z = f z + g z :=
  apply_eq (eventuallyEq_add _ _ _) (hf.add hg).meromorphicNFAt

theorem mul_apply {f g : Mer} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    (f * g) z = f z * g z :=
  apply_eq (eventuallyEq_mul _ _ _) (hf.mul hg).meromorphicNFAt

theorem analyticAt_of_ne_zero {f : Mer} {z : ℂ} (h : f z ≠ 0) : AnalyticAt ℂ f z :=
  (f.nf z).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((f.nf z).meromorphicOrderAt_eq_zero_iff.mpr h).ge


theorem mul_apply_left {f : Mer} {z : ℂ} (hf : f z ≠ 0) (g : Mer) :
    (f * g) z = f z * g z :=
  apply_eq (eventuallyEq_mul _ _ _) ((g.nf z).smul_analytic (analyticAt_of_ne_zero hf) hf)

theorem mul_apply_right (f : Mer) {g : Mer} {z : ℂ} (hg : g z ≠ 0) :
    (f * g) z = f z * g z := by
  rw [mul_comm, mul_apply_left hg, mul_comm]

@[simp] theorem const_mul_apply (c : ℂ) (f : Mer) (z : ℂ) :
    (const c * f) z = c * f z := by
  by_cases h : c = 0
  · simp [h]
  · exact mul_apply_left (show const c z ≠ 0 from h) f

@[simp] theorem smul_apply (c : ℂ) (f : Mer) (z : ℂ) : (c • f) z = c • f z :=
  const_mul_apply _ _ _


section Precomp
variable (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z) (dg : ∀ z, deriv g z ≠ 0)

def preAux (hg : ∀ z, AnalyticAt ℂ g z) (f : Mer) : Mer :=
  ⟨f ∘ g, fun z => (f.nf _).comp_analyticAt (hg z)⟩

include hg dg in
theorem tendsto_punct (z : ℂ) : Tendsto g (𝓝[≠] z) (𝓝[≠] g z) :=
  (hg z).differentiableAt.hasDerivAt.tendsto_nhdsNE (dg z)

include dg in
/-- Precompose by a nonsingular entire function. -/
def precomp : Mer →+* Mer where
  toFun := preAux g hg
  map_zero' := rfl
  map_one' := rfl
  map_add' f f' := by
    apply eq_of_eventuallyEq (z := 0)
    refine EventuallyEq.trans ?_ (eventuallyEq_add _ _ _).symm
    exact (eventuallyEq_add f f' _).comp_tendsto (tendsto_punct g hg dg 0)
  map_mul' f f' := by
    apply eq_of_eventuallyEq (z := 0)
    refine EventuallyEq.trans ?_ (eventuallyEq_mul _ _ _).symm
    exact (eventuallyEq_mul f f' _).comp_tendsto (tendsto_punct g hg dg 0)

@[simp] theorem precomp_apply (f : Mer) (z : ℂ) : precomp g hg dg f z = f (g z) := rfl

end Precomp

end Mer

/-- Group of nonzero meromorphic functions. -/
def MerUnits := Merˣ

namespace MerUnits

instance : CommGroup MerUnits := inferInstanceAs (CommGroup Merˣ)
instance : Inhabited MerUnits := ⟨1⟩

/-- Tautological identification with units. -/
def unitsEquiv : MerUnits ≃* Merˣ := MulEquiv.refl _

/-- Forget nonzeroness. -/
def val : MerUnits →* Mer := Units.coeHom Mer

instance : Coe MerUnits Mer := ⟨val⟩
def toFun (f : MerUnits) : ℂ → ℂ := val f
instance : CoeFun MerUnits (fun _ => ℂ → ℂ) := ⟨toFun⟩

@[simp] theorem val_apply (f : MerUnits) (z : ℂ) : val f z = f z := rfl

theorem val_ne_zero (f : MerUnits) : val f ≠ 0 := (unitsEquiv f).ne_zero
theorem val_injective : Function.Injective val := fun _ _ => Units.ext

@[ext] theorem ext {f g : MerUnits} (h : ∀ z, f z = g z) : f = g :=
  val_injective (Mer.ext h)

theorem meromorphic (f : MerUnits) : Meromorphic f := (val f).meromorphic
theorem nf (f : MerUnits) (z : ℂ) : MeromorphicNFAt f z := (val f).nf z

theorem eq_of_eventuallyEq {f g : MerUnits} {z : ℂ} (h : f =ᶠ[𝓝[≠] z] g) : f = g :=
  val_injective (Mer.eq_of_eventuallyEq h)

def ofMer (f : Mer) (hf : f ≠ 0) : MerUnits := Units.mk0 f hf

@[simp] theorem val_ofMer (f : Mer) (hf : f ≠ 0) : val (ofMer f hf) = f := rfl

@[simp] theorem one_apply (z : ℂ) : (1 : MerUnits) z = 1 := rfl

@[simp] theorem ofMer_apply (f : Mer) (hf : f ≠ 0) (z : ℂ) :
    ofMer f hf z = f z := rfl

theorem eventuallyEq_mul (f g : MerUnits) (z : ℂ) :
    f * g =ᶠ[𝓝[≠] z] fun w => f w * g w :=
  Mer.eventuallyEq_mul (val f) (val g) z

theorem eventually_ne_zero (f : MerUnits) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := Mer.eventually_ne_zero f.val_ne_zero z

@[simp] theorem val_inv (f : MerUnits) : val f⁻¹ = (val f)⁻¹ :=
  Units.val_inv_eq_inv_val (unitsEquiv f)

@[simp] theorem inv_apply (f : MerUnits) (z : ℂ) : f⁻¹ z = (f z)⁻¹ := by
  rw [← val_apply, val_inv, Mer.inv_apply, val_apply]

theorem order_ne_top (f : MerUnits) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ :=
  Mer.order_ne_top f.val_ne_zero z

/-- Order of vanishing, negative at poles. -/
def ord (f : MerUnits) (z : ℂ) : ℤ := (meromorphicOrderAt f z).untop (f.order_ne_top z)

@[simp] theorem meromorphicOrderAt_eq (f : MerUnits) (z : ℂ) :
    meromorphicOrderAt f z = f.ord z :=
  (WithTop.coe_untop _ _).symm

theorem ord_nonneg_iff (f : MerUnits) (z : ℂ) :
    0 ≤ f.ord z ↔ AnalyticAt ℂ f z := by
  simpa using (f.nf z).meromorphicOrderAt_nonneg_iff_analyticAt

theorem ord_eq_zero_iff (f : MerUnits) (z : ℂ) :
    f.ord z = 0 ↔ f z ≠ 0 := by
  simpa using (f.nf z).meromorphicOrderAt_eq_zero_iff

theorem ord_eq_iff (f : MerUnits) (z : ℂ) (n : ℤ) :
    f.ord z = n ↔ meromorphicOrderAt f z = n := by simp

@[simp] theorem ord_one (z : ℂ) : ord 1 z = 0 :=
  (ord_eq_zero_iff _ _).mpr one_ne_zero

@[simp] theorem ord_mul (f g : MerUnits) (z : ℂ) :
    (f * g).ord z = f.ord z + g.ord z := by
  rw [ord_eq_iff, meromorphicOrderAt_congr (eventuallyEq_mul f g z)]
  simpa using! meromorphicOrderAt_mul (f.meromorphic z) (g.meromorphic z)

@[simp] theorem ord_inv (f : MerUnits) (z : ℂ) : f⁻¹.ord z = - f.ord z := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ord_mul, inv_mul_cancel, ord_one]

@[simp] theorem ord_div (f g : MerUnits) (z : ℂ) :
    (f / g).ord z = f.ord z - g.ord z := by simp [div_eq_mul_inv, sub_eq_add_neg]

/-- Order at z as a homomorphism. -/
def ordHom (z : ℂ) : MerUnits →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (f.ord z)
  map_one' := ord_one z
  map_mul' f g := ord_mul f g z

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem ord_pow (f : MerUnits) (n : ℕ) (z : ℂ) :
    (f ^ n).ord z = n * f.ord z := by
  have := map_pow (ordHom z) f n
  simpa [ordHom] using congrArg Multiplicative.toAdd this

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem ord_zpow (f : MerUnits) (n : ℤ) (z : ℂ) :
    (f ^ n).ord z = n * f.ord z := by
  have := map_zpow (ordHom z) f n
  simpa [ordHom] using congrArg Multiplicative.toAdd this

@[simp] theorem ord_prod {ι : Type*} (s : Finset ι) (f : ι → MerUnits) (z : ℂ) :
    (∏ i ∈ s, f i).ord z = ∑ i ∈ s, (f i).ord z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [h, ih]

@[simp] theorem ord_multiset_prod (s : Multiset MerUnits) (z : ℂ) :
    s.prod.ord z = (s.map (·.ord z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem mul_apply {f g : MerUnits} {z : ℂ} (hf : 0 ≤ f.ord z) (hg : 0 ≤ g.ord z) :
    (f * g) z = f z * g z :=
  Mer.mul_apply (f := val f) (g := val g)
    ((ord_nonneg_iff _ _).mp hf) ((ord_nonneg_iff _ _).mp hg)

theorem mul_apply_left {f : MerUnits} {z : ℂ} (hf : f z ≠ 0) (g : MerUnits) :
    (f * g) z = f z * g z :=
  Mer.mul_apply_left (f := val f) hf (val g)

theorem mul_apply_right (f : MerUnits) {g : MerUnits} {z : ℂ} (hg : g z ≠ 0) :
    (f * g) z = f z * g z := by
  rw [mul_comm, mul_apply_left hg, mul_comm]

theorem div_apply (f : MerUnits) {g : MerUnits} {z : ℂ} (hg : g z ≠ 0) :
    (f / g) z = f z / g z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_apply_right, inv_apply]
  rw [inv_apply]
  exact inv_ne_zero hg

theorem prod_apply {ι : Type*} {s : Finset ι} {f : ι → MerUnits} {z : ℂ}
    (hf : ∀ i ∈ s, 0 ≤ (f i).ord z) : (∏ i ∈ s, f i) z = ∏ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
      rw [Finset.prod_insert h, Finset.prod_insert h]
      rw [Finset.forall_mem_insert] at hf
      rw [mul_apply hf.1 (by simpa using Finset.sum_nonneg hf.2), ih hf.2]

@[simp] theorem pow_apply (f : MerUnits) (n : ℕ) (z : ℂ) : (f ^ n) z = f z ^ n := by
  by_cases hf : f z ≠ 0
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_right _ hf, ih, pow_succ]
  · by_cases hn : n = 0
    · simp [hn]
    have ho : (f ^ n).ord z ≠ 0 := by
      rw [ord_pow]
      exact mul_ne_zero (by exact_mod_cast hn) ((ord_eq_zero_iff _ _).not.mpr hf)
    simp [not_not.mp hf, not_not.mp ((ord_eq_zero_iff _ _).not.mp ho), zero_pow hn]

@[simp] theorem zpow_apply (f : MerUnits) (n : ℤ) (z : ℂ) : (f ^ n) z = f z ^ n := by
  cases n <;> simp [zpow_negSucc]

/-- Constant nonzero meromorphic function. -/
def const : ℂˣ →* MerUnits := Units.map Mer.const.toMonoidHom

@[simp] theorem const_apply (c : ℂˣ) (z : ℂ) : const c z = c := rfl

@[simp] theorem val_const (c : ℂˣ) : val (const c) = Mer.const c := rfl

@[simp] theorem ord_const (c : ℂˣ) (z : ℂ) : (const c).ord z = 0 :=
  (ord_eq_zero_iff _ _).mpr c.ne_zero

@[simp] theorem const_mul_apply (c : ℂˣ) (f : MerUnits) (z : ℂ) :
    (const c * f) z = c * f z :=
  mul_apply_left (f := const c) c.ne_zero f

section Precomp
variable (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z) (dg : ∀ z, deriv g z ≠ 0)

/-- Precompose by a nonsingular entire function. -/
def precomp : MerUnits →* MerUnits :=
  Units.map (Mer.precomp g hg dg).toMonoidHom

@[simp] theorem precomp_apply (f : MerUnits) (z : ℂ) : precomp g hg dg f z = f (g z) := rfl

@[simp] theorem ord_precomp (f : MerUnits) (z : ℂ) :
    (precomp g hg dg f).ord z = f.ord (g z) := by
  rw [ord_eq_iff, ← meromorphicOrderAt_eq]
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (hg z) (dg z)

end Precomp

/-- Affine change `f (a*z+b)`. -/
def affine (a : ℂˣ) (b : ℂ) : MerUnits →* MerUnits :=
  precomp (fun z => a * z + b)
    (fun _ => by fun_prop) (fun _ => by simp)

@[simp] theorem affine_apply (a : ℂˣ) (b : ℂ) (f : MerUnits) (z : ℂ) :
    affine a b f z = f (a * z + b) := rfl

@[simp] theorem ord_affine (a : ℂˣ) (b : ℂ) (f : MerUnits) (z : ℂ) :
    (affine a b f).ord z = f.ord (a * z + b) := by simp [affine]

/-- Translate `f (z+b)`. -/
def translate (b : ℂ) : MerUnits →* MerUnits :=
  precomp (· + b) (fun _ => by fun_prop) (fun _ => by simp)

@[simp] theorem translate_apply (b : ℂ) (f : MerUnits) (z : ℂ) :
    translate b f z = f (z + b) := rfl

@[simp] theorem ord_translate (b : ℂ) (f : MerUnits) (z : ℂ) :
    (translate b f).ord z = f.ord (z + b) := by simp [translate]

@[simp] theorem translate_zero (f : MerUnits) : translate 0 f = f := by ext; simp

@[simp] theorem translate_translate (a b : ℂ) (f : MerUnits) :
    translate a (translate b f) = translate (a + b) f := by ext; simp [add_assoc]

@[simp] theorem translate_const (a : ℂ) (c : ℂˣ) : translate a (const c) = const c := by
  ext; simp

/-- Reflection `f (b-z)`. -/
def reflect (b : ℂ) : MerUnits →* MerUnits :=
  precomp (b - ·) (fun _ => by fun_prop) (fun _ => by simp)

@[simp] theorem reflect_apply (b : ℂ) (f : MerUnits) (z : ℂ) :
    reflect b f z = f (b - z) := rfl

@[simp] theorem ord_reflect (b : ℂ) (f : MerUnits) (z : ℂ) :
    (reflect b f).ord z = f.ord (b - z) := by simp [reflect]

@[simp] theorem reflect_reflect (a b : ℂ) (f : MerUnits) :
    reflect a (reflect b f) = translate (b - a) f := by
  ext; simp only [reflect_apply, translate_apply]; congr 1; abel

@[simp] theorem translate_reflect (a b : ℂ) (f : MerUnits) :
    translate a (reflect b f) = reflect (b - a) f := by
  ext; simp only [reflect_apply, translate_apply]; congr 1; abel

@[simp] theorem reflect_translate (a b : ℂ) (f : MerUnits) :
    reflect a (translate b f) = reflect (a + b) f := by
  ext; simp only [reflect_apply, translate_apply]; congr 1; abel

@[simp] theorem reflect_const (a : ℂ) (c : ℂˣ) : reflect a (const c) = const c := by ext; simp

/-- Bundle an entire function which does not vanish identically. -/
def ofEntire (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) (hne : ∃ z, f z ≠ 0) : MerUnits :=
  ofMer (Mer.ofEntire f hf) (by
    obtain ⟨z, hz⟩ := hne
    exact fun h => hz (congrArg (· z) h))

@[simp] theorem ofEntire_apply (f : ℂ → ℂ) (hf hne) (z : ℂ) :
    ofEntire f hf hne z = f z := rfl

/-- Normalize a nonzero meromorphic function. -/
def of (f : ℂ → ℂ) (hf : Meromorphic f) (hne : ∃ z, meromorphicOrderAt f z ≠ ⊤) : MerUnits :=
  ofMer (Mer.of f hf) (by
    obtain ⟨z, hz⟩ := hne
    intro he
    apply hz
    rw [← meromorphicOrderAt_congr (Mer.eventuallyEq_of f hf z), he]
    exact meromorphicOrderAt_eq_top_iff.mpr EventuallyEq.rfl)

theorem eventuallyEq_of (f : ℂ → ℂ) (hf hne) (z : ℂ) :
    of f hf hne =ᶠ[𝓝[≠] z] f :=
  Mer.eventuallyEq_of f hf z

theorem of_apply {f : ℂ → ℂ} (hf hne) {z : ℂ} (hz : MeromorphicNFAt f z) :
    of f hf hne z = f z :=
  Mer.of_apply hf hz

end MerUnits
end OAI.NumberTheory.Langlands
