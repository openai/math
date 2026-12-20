module
public import OAI.NumberTheory.ShaAV.Line.Evaluation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.NumberTheory.ShaAV.PV.Regular

/-!
# Regular detection by linear tests

Unknowns live in a fixed finite-dimensional vector space. A system of regular linear tests,
separating at one point, continues to separate near that point; also, regular test readings
force regularity of the unknown. We package the linear algebra in `detect` below.
-/

public section

open Filter Matrix Module

namespace SAV.PV

variable {X : PV} {b : X} {ι : Type*} {V : Type} [AddCommGroup V] [Module ℂ V]

section matrix
variable [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℂ}

lemma RegAt.det (h : ∀ i j, X.RegAt b (fun x => A x i j)) :
    X.RegAt b (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply']
  rw [← Finset.sum_fn]
  apply RegAt.sum
  intro σ _
  have hp (s : Finset ι) : X.RegAt b (fun x => ∏ i ∈ s, A x (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact RegAt.one
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h _ _).mul ih
  exact (RegAt.const _).mul (hp _)

lemma eventually_unit_matrix (h : ∀ i j, X.RegAt b (fun x => A x i j)) (hu : IsUnit (A b)) :
    ∀ᶠ x in X.nhds b, IsUnit (A x) := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  exact (RegAt.det h).eventually_ne hu

private lemma solve_regular (h : ∀ i j, X.RegAt b (fun x => A x i j)) (hu : IsUnit (A b))
    (w : X → ι → ℂ) (hw : ∀ i, X.RegAt b (fun x => (A x *ᵥ w x) i)) (j : ι) :
    X.RegAt b (fun x => w x j) := by
  have hid (x) : (A x).cramer (A x *ᵥ w x) j = w x j * (A x).det := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hnum : X.RegAt b (fun x => (A x).cramer (A x *ᵥ w x) j) := by
    simp_rw [cramer_apply]
    refine RegAt.det fun i k => ?_
    simp_rw [updateCol_apply]
    by_cases hx : k = j
    · simpa [hx] using hw i
    · simpa [hx] using h i k
  have hd : (A b).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  refine (hnum.div (RegAt.det h) hd).congr ?_
  filter_upwards [(RegAt.det h).eventually_ne hd] with x hx
  exact (div_eq_iff hx).mpr (hid x)

end matrix

/--
Suppose there are separating regularly varying linear tests `r x : Dual ℂ V`. More precisely,
consider as "good" those tests whose coefficients and readings on `u` are regular near `b`,
and which annihilate the sets `P x`. If the good tests separate at `b`, then:

* `P x` consists at most of zero for nearby `x`;
* `u` has regular coordinates.

We phrase separation without choosing an index set of tests.
-/
theorem detect [FiniteDimensional ℂ V] (b : X) (P : X → V → Prop) (u : X → V)
    (hsep : ∀ v : V,
      (∀ r : X → Dual ℂ V,
        (∀ c : V, X.RegAt b (fun x => r x c)) →
        (∀ x c, P x c → r x c = 0) →
        X.RegAt b (fun x => r x (u x)) →
        r b v = 0) → v = 0) :
    (∀ᶠ x in X.nhds b, ∀ v, P x v → v = 0) ∧
    ∃ (ι : Type) (B : Basis ι ℂ V), ∀ i, X.RegAt b (fun x => B.repr (u x) i) := by
  classical
  let R := {r : X → Dual ℂ V //
    (∀ c : V, X.RegAt b (fun x => r x c)) ∧
    (∀ x c, P x c → r x c = 0) ∧
    X.RegAt b (fun x => r x (u x))}
  have h₀ (v : V) (hv : ∀ r : R, r.val b v = 0) : v = 0 :=
    hsep v fun r h₁ h₂ h₃ => hv ⟨r, h₁, h₂, h₃⟩
  obtain ⟨s, hs, -, B, hB⟩ := coordinates_of_separating (fun r : R => r.val b)
    h₀ (linearIndepOn_empty ..)
  letI := hs.fintype
  let A (x : X) : Matrix s s ℂ := of fun i j => i.val.val x (B j)
  have hA (i j) : X.RegAt b (fun x => A x i j) := i.val.prop.1 _
  have hid : A b = 1 := by
    ext i j
    rw [one_apply]
    change i.val.val b (B j) = _
    rw [← hB, Basis.repr_self_apply]
    simp only [eq_comm]
  have hunit : IsUnit (A b) := hid.symm ▸ isUnit_one
  have mul (x) (v) (i) : (A x *ᵥ B.equivFun v) i = i.val.val x v := by
    calc
      _ = i.val.val x (∑ j, B.repr v j • B j) := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = _ := by rw [Basis.sum_repr]
  constructor
  · filter_upwards [eventually_unit_matrix hA hunit] with x hx
    intro v hv
    apply B.equivFun.injective
    apply mulVec_injective_iff_isUnit.mpr hx
    ext i
    rw [mul, mul, map_zero]
    exact i.val.prop.2.1 x v hv
  · refine ⟨s, B, solve_regular hA hunit (fun x => B.equivFun (u x)) ?_⟩
    intro i
    simp_rw [mul]
    exact i.val.prop.2.2

/-- Interpolation persists near a point if the interpolants admit local lifts,
varying regularly at test points after row scaling. -/
lemma interpolation_persists {T : Type*} {a : Set T} (ha : a.Finite)
    (F : X → Submodule ℂ (T → ℂ)) (h : Interpolates a (F b))
    (u : a → X → ℂ) (hu : ∀ i x, u i x ≠ 0)
    (lift : ∀ g ∈ F b, ∃ s : X → T → ℂ,
      (∀ x, s x ∈ F x) ∧ s b = g ∧ ∀ i : a, X.RegAt b (fun x => s x i / u i x)) :
    ∀ᶠ x in X.nhds b, Interpolates a (F x) := by
  classical
  letI := ha.fintype
  have aux (j : a) : ∃ s : X → T → ℂ,
      (∀ x, s x ∈ F x) ∧
      (∀ i : a, s b i = if i = j then u i b else 0) ∧
      ∀ i : a, X.RegAt b (fun x => s x i / u i x) := by
    obtain ⟨g, hg, he⟩ := h (fun i => if i = j then u i b else 0)
    obtain ⟨s, h₁, rfl, h₂⟩ := lift g hg
    exact ⟨s, h₁, he, h₂⟩
  choose s hs he hr using aux
  let A (x : X) : Matrix a a ℂ := of fun i j => s j x i / u i x
  have hid : A b = 1 := by
    ext i j
    simp [A, he, one_apply, ite_div, hu]
  have hreg (i j) : X.RegAt b (fun x => A x i j) := hr j i
  filter_upwards [eventually_unit_matrix hreg (hid.symm ▸ isUnit_one)] with x hx
  intro v
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.mpr hx (fun i => v i / u i x)
  refine ⟨∑ j, c j • s j x,
    Submodule.sum_mem _ (fun j _ => (F x).smul_mem _ (hs j x)), ?_⟩
  intro i
  apply (div_left_inj' (hu i x)).mp
  rw [← show (A x *ᵥ c) i = v i / u i x from congrFun hc i, Finset.sum_apply,
      div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    change c j * s j x i * (u i x)⁻¹ = s j x i / u i x * c j
    rw [mul_assoc, div_eq_mul_inv, mul_comm]

end SAV.PV
