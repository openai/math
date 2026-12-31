module

public import OAI.NumberTheory.Langlands.MerBasic

/-!
# Regularity and evaluation

The subalgebra `Mer.Reg z` of meromorphic functions regular at a point, and evaluation
as an algebra homomorphism. Also identity principles and translation/reflection.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands

namespace Mer

variable {f g : Mer} {z : ℂ}

theorem eq_of_frequently_eq (h : ∃ᶠ w in 𝓝[≠] z, f w = g w) : f = g := by
  by_contra hfg
  have hne : f + -g ≠ 0 := sub_ne_zero.mpr hfg
  obtain ⟨w, hw, hw', hw''⟩ :=
    (h.and_eventually ((eventually_ne_zero hne z).and (eventuallyEq_add f (-g) z))).exists
  exact hw' (hw''.trans (by simp [hw]))

/-- Two meromorphic functions agreeing in a right half-plane are equal. -/
theorem ext_right (h : f =ᶠ[comap Complex.re atTop] g) : f = g := by
  obtain ⟨s, hs, hsg⟩ := h
  obtain ⟨x, hx⟩ := eventually_atTop.mp hs
  apply eq_of_eventuallyEq (z := ((x + 1 : ℝ) : ℂ))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show x < ((x + 1 : ℝ) : ℂ).re by simp)))] with w hw
  exact hsg (hx _ hw.le)


theorem nf_congr {f : Mer} {g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝[≠] z] g)
    (hg : MeromorphicNFAt g z) : f =ᶠ[𝓝 z] g :=
  ((f.nf z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h

theorem analyticAt_congr_of_eq {f : Mer} {g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝[≠] z] g)
    (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ f z :=
  (analyticAt_congr (nf_congr h hg.meromorphicNFAt)).mpr hg

/-- The local subalgebra of functions regular at `z`. -/
def Reg (z : ℂ) : Subalgebra ℂ Mer where
  carrier := {f | AnalyticAt ℂ f z}
  algebraMap_mem' _ := analyticAt_const
  add_mem' hf hg := analyticAt_congr_of_eq (eventuallyEq_add _ _ _) (hf.add hg)
  mul_mem' hf hg := analyticAt_congr_of_eq (eventuallyEq_mul _ _ _) (hf.mul hg)

theorem mem_Reg : f ∈ Reg z ↔ AnalyticAt ℂ f z := Iff.rfl

theorem mem_Reg_iff : f ∈ Reg z ↔ 0 ≤ meromorphicOrderAt f z :=
  (f.nf z).meromorphicOrderAt_nonneg_iff_analyticAt.symm

theorem mem_Reg_of_ne_zero (hf : f z ≠ 0) : f ∈ Reg z :=
  analyticAt_of_ne_zero hf

@[simp] theorem const_mem_Reg (c z : ℂ) : const c ∈ Reg z := analyticAt_const

theorem inv_mem_Reg (hf : f z ≠ 0) : f⁻¹ ∈ Reg z :=
  mem_Reg_of_ne_zero (by simp [hf])

theorem div_mem_Reg (hf : f ∈ Reg z) (hg : g z ≠ 0) : f / g ∈ Reg z := by
  rw [div_eq_mul_inv]
  exact (Reg z).mul_mem hf (inv_mem_Reg hg)

/-- Evaluation on functions regular at `z`. -/
def eval (z : ℂ) : Reg z →ₐ[ℂ] ℂ where
  toFun f := (f : Mer) z
  map_one' := rfl
  map_zero' := rfl
  map_mul' f g := mul_apply f.prop g.prop
  map_add' f g := add_apply f.prop g.prop
  commutes' _ := rfl

@[simp] theorem eval_apply (z : ℂ) (f : Reg z) : eval z f = (f : Mer) z := rfl

/-- Regular on a set (analytic at each of its points). -/
def regOn (s : Set ℂ) : Subalgebra ℂ Mer := ⨅ z ∈ s, Reg z

theorem mem_regOn {s : Set ℂ} : f ∈ regOn s ↔ ∀ z ∈ s, f ∈ Reg z := by
  simp [regOn]

theorem add_apply_reg (hf : f ∈ Reg z) (hg : g ∈ Reg z) :
    (f + g) z = f z + g z := add_apply hf hg

theorem mul_apply_reg (hf : f ∈ Reg z) (hg : g ∈ Reg z) :
    (f * g) z = f z * g z := mul_apply hf hg

theorem sub_apply (hf : f ∈ Reg z) (hg : g ∈ Reg z) :
    (f - g) z = f z - g z := by
  simp [sub_eq_add_neg, add_apply_reg hf ((Reg z).neg_mem hg)]

theorem div_apply (f : Mer) (hg : g z ≠ 0) :
    (f / g) z = f z / g z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_apply_right, inv_apply]
  simp [hg]

variable {ι : Type*}

theorem sum_apply {s : Finset ι} {f : ι → Mer} (hf : ∀ i ∈ s, f i ∈ Reg z) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
      rw [Finset.forall_mem_insert] at hf
      rw [Finset.sum_insert h, Finset.sum_insert h,
        add_apply_reg hf.1 ((Reg z).sum_mem hf.2), ih hf.2]

theorem prod_apply {s : Finset ι} {f : ι → Mer} (hf : ∀ i ∈ s, f i ∈ Reg z) :
    (∏ i ∈ s, f i) z = ∏ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
      rw [Finset.forall_mem_insert] at hf
      rw [Finset.prod_insert h, Finset.prod_insert h,
        mul_apply_reg hf.1 ((Reg z).prod_mem hf.2), ih hf.2]

theorem eventuallyEq_sub (f g : Mer) (z : ℂ) :
    f - g =ᶠ[𝓝[≠] z] fun w => f w - g w := by
  simpa [sub_eq_add_neg] using eventuallyEq_add f (-g) z

theorem eventuallyEq_div (f g : Mer) (z : ℂ) :
    f / g =ᶠ[𝓝[≠] z] fun w => f w / g w := by
  simpa [div_eq_mul_inv] using eventuallyEq_mul f g⁻¹ z

theorem eventually_reg (f : Mer) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, f ∈ Reg w := by
  rcases eq_or_ne f 0 with rfl|h
  · exact Eventually.of_forall fun w => (Reg w).zero_mem
  · exact (eventually_ne_zero h z).mono fun _ => mem_Reg_of_ne_zero

theorem eventually_reg_all (s : Finset ι) (f : ι → Mer) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, ∀ i ∈ s, f i ∈ Reg w :=
  (eventually_all_finset s).mpr fun _ _ => eventually_reg _ _

theorem eventuallyEq_sum (s : Finset ι) (f : ι → Mer) (z : ℂ) :
    (∑ i ∈ s, f i : Mer) =ᶠ[𝓝[≠] z] fun w => ∑ i ∈ s, f i w :=
  (eventually_reg_all s f z).mono fun _ => sum_apply

theorem eventuallyEq_prod (s : Finset ι) (f : ι → Mer) (z : ℂ) :
    (∏ i ∈ s, f i : Mer) =ᶠ[𝓝[≠] z] fun w => ∏ i ∈ s, f i w :=
  (eventually_reg_all s f z).mono fun _ => prod_apply

@[simp] theorem pow_apply (f : Mer) (n : ℕ) (z : ℂ) : (f ^ n) z = f z ^ n := by
  apply apply_eq
  · filter_upwards [eventually_reg f z] with w hw
    simpa using map_pow (eval w) ⟨f,hw⟩ n
  · simpa using! ((f.nf z).zpow (n := n))

@[simp] theorem zpow_apply (f : Mer) (n : ℤ) (z : ℂ) : (f ^ n) z = f z ^ n := by
  cases n <;> simp [zpow_negSucc]

/-- Translation `f(z+b)`. -/
def translate (b : ℂ) : Mer →ₐ[ℂ] Mer where
  __ := precomp (· + b) (fun _ => by fun_prop) (fun _ => by simp)
  commutes' _ := rfl

@[simp] theorem translate_apply (b : ℂ) (f : Mer) (z : ℂ) :
    translate b f z = f (z + b) := rfl

@[simp] theorem translate_zero (f : Mer) : translate 0 f = f := by ext; simp

@[simp] theorem translate_translate (a b : ℂ) (f : Mer) :
    translate a (translate b f) = translate (a + b) f := by ext; simp [add_assoc]

@[simp] theorem translate_const (a c : ℂ) : translate a (const c) = const c := rfl

@[simp] theorem meromorphicOrderAt_translate (f : Mer) (b z : ℂ) :
    meromorphicOrderAt (translate b f) z = meromorphicOrderAt f (z + b) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero (g := (· + b)) (by fun_prop) (by simp)

@[simp] theorem translate_mem_Reg (f : Mer) (b z : ℂ) :
    translate b f ∈ Reg z ↔ f ∈ Reg (z + b) := by simp [mem_Reg_iff]

/-- Reflection `f(b-z)`. -/
def reflect (b : ℂ) : Mer →ₐ[ℂ] Mer where
  __ := precomp (b - ·) (fun _ => by fun_prop) (fun _ => by simp)
  commutes' _ := rfl

@[simp] theorem reflect_apply (b : ℂ) (f : Mer) (z : ℂ) : reflect b f z = f (b - z) := rfl

@[simp] theorem reflect_reflect (a b : ℂ) (f : Mer) :
    reflect a (reflect b f) = translate (b - a) f := by
  ext; simp only [reflect_apply, translate_apply]; congr 1; abel

@[simp] theorem translate_reflect (a b : ℂ) (f : Mer) :
    translate a (reflect b f) = reflect (b - a) f := by
  ext; simp only [reflect_apply, translate_apply]; congr 1; abel

@[simp] theorem reflect_translate (a b : ℂ) (f : Mer) :
    reflect a (translate b f) = reflect (a + b) f := by
  ext; simp only [reflect_apply, translate_apply]; congr 1; abel

@[simp] theorem reflect_const (a c : ℂ) : reflect a (const c) = const c := rfl

@[simp] theorem meromorphicOrderAt_reflect (f : Mer) (b z : ℂ) :
    meromorphicOrderAt (reflect b f) z = meromorphicOrderAt f (b - z) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero (g := (b - ·)) (by fun_prop) (by simp)

@[simp] theorem reflect_mem_Reg (f : Mer) (b z : ℂ) :
    reflect b f ∈ Reg z ↔ f ∈ Reg (b - z) := by simp [mem_Reg_iff]

end Mer
namespace MerUnits

variable {f g : MerUnits} {z : ℂ}

theorem ext_right (h : f =ᶠ[comap Complex.re atTop] g) : f = g :=
  val_injective (Mer.ext_right h)

theorem eq_of_frequently_eq (h : ∃ᶠ w in 𝓝[≠] z, f w = g w) : f = g :=
  val_injective (Mer.eq_of_frequently_eq h)

@[simp] theorem val_translate (b : ℂ) (f : MerUnits) :
    val (translate b f) = Mer.translate b (val f) := rfl

@[simp] theorem val_reflect (b : ℂ) (f : MerUnits) :
    val (reflect b f) = Mer.reflect b (val f) := rfl

@[simp] theorem val_mem_Reg : val f ∈ Mer.Reg z ↔ 0 ≤ f.ord z :=
  (ord_nonneg_iff _ _).symm

theorem eventuallyEq_prod {ι : Type*} (s : Finset ι) (f : ι → MerUnits) (z : ℂ) :
    (∏ i ∈ s, f i : MerUnits) =ᶠ[𝓝[≠] z] fun w => ∏ i ∈ s, f i w := by
  change ⇑(val _) =ᶠ[𝓝[≠] z] _
  rw [map_prod]
  exact Mer.eventuallyEq_prod _ _ _

end MerUnits
end OAI.NumberTheory.Langlands
