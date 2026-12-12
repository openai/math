module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Abstract field derivations of ℂ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-- Abstract field derivations of ℂ. -/
abbrev CDer := Derivation ℚ ℂ ℂ

namespace CDer

theorem eq_zero_qbar (D : CDer) {z : ℂ} (h : z ∈ qbar) : D z = 0 :=
  FieldDerivation.deriv_zero_of_isAlgebraic D (mem_algebraicClosure_iff.mp h)

/-- Subfield annihilated by a derivation. -/
def constField (D : CDer) : IntermediateField qbar ℂ where
  carrier := {z | D z = 0}
  mul_mem' := by
    intro x y (hx : D x = 0) (hy : D y = 0)
    show D _ = 0
    rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro x y (hx : D x = 0) (hy : D y = 0)
    show D _ = 0
    rw [map_add, hx, hy, add_zero]
  inv_mem' := by
    intro x (hx : D x = 0)
    show D _ = 0
    rw [D.leibniz_inv, hx, smul_zero]
  algebraMap_mem' x := D.eq_zero_qbar x.property

variable {D : CDer}

theorem mem_constField {z : ℂ} : z ∈ D.constField ↔ D z = 0 := Iff.rfl

variable {K : Type*} [Field K] [Algebra K ℂ]

/-- Regard a derivation as K-linear when it vanishes there. -/
def over (D : CDer) (h : ∀ a : K, D (algebraMap K ℂ a) = 0) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := map_add D
  map_smul' a z := by
    rw [RingHom.id_apply, Algebra.smul_def, D.leibniz, h a, smul_zero,
      add_zero, Algebra.smul_def a]; rfl
  leibniz' := D.leibniz
  map_one_eq_zero' := D.map_one_eq_zero

@[simp]
theorem over_apply (h : ∀ a : K, D (algebraMap K ℂ a) = 0) (z : ℂ) :
    D.over h z = D z := rfl

variable {ι : Type*} {x : ι → ℂ}

theorem algebraicIndependent {K : IntermediateField qbar ℂ}
    (h : ∀ v : ι → ℂ, ∃ D : CDer, K ≤ D.constField ∧ ∀ i, D (x i) = v i) :
    AlgebraicIndependent K x := by
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro v
  obtain ⟨D,hD,hv⟩ := h v
  exact ⟨D.over (fun a => hD a.property), hv⟩

set_option backward.isDefEq.respectTransparency false in
open KaehlerDifferential in
theorem algebraicIndependent_of_relations {K : IntermediateField qbar ℂ}
    (h : ∀ (s : Finset ι) (c : ι → ℂ),
      (∀ D : CDer, K ≤ D.constField → ∑ i ∈ s, c i * D (x i) = 0) → ∀ i ∈ s, c i = 0) :
    AlgebraicIndependent K x := by
  rw [Fields.ai_iff_li_differential, linearIndependent_iff']
  intro s c hc
  apply h s c
  intro d hd
  have := congrArg (d.over (K := K) (fun a => hd a.property)).liftKaehlerDifferential hc
  simpa only [map_sum, map_smul, Function.comp_apply,
    Derivation.liftKaehlerDifferential_comp_D, over_apply, smul_eq_mul, map_zero] using this

theorem algebraicIndependent_of_linearIndependent {K : IntermediateField qbar ℂ}
    {J : Type*} {dd : J → CDer} (h : ∀ j, K ≤ (dd j).constField)
    (hi : LinearIndependent ℂ (fun i j => dd j (x i))) :
    AlgebraicIndependent K x := by
  refine algebraicIndependent_of_relations fun s c hs => linearIndependent_iff'.mp hi s c ?_
  ext j
  simpa [Finset.sum_apply] using hs (dd j) (h j)

theorem algebraicIndependent_of_triangular {K : IntermediateField qbar ℂ}
    {α : Type*} [LinearOrder α] (r : ι → α)
    (h : ∀ i, ∃ D : CDer, K ≤ D.constField ∧ D (x i) ≠ 0 ∧
      ∀ j, j ≠ i → r j ≤ r i → D (x j) = 0) :
    AlgebraicIndependent K x := by
  classical
  refine algebraicIndependent_of_relations fun s c hs j hj => ?_
  by_contra hj'
  obtain ⟨i, hi, him⟩ := Finset.exists_max_image (s.filter (fun i => c i ≠ 0)) r
    ⟨j, Finset.mem_filter.mpr ⟨hj, hj'⟩⟩
  obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨d, hd, hn, hv⟩ := h i
  specialize hs d hd
  rw [Finset.sum_eq_single_of_mem i hi] at hs
  · exact mul_ne_zero hi' hn hs
  intro k hk hne
  by_cases hc : c k = 0
  · rw [hc, zero_mul]
  rw [hv k hne (him k (Finset.mem_filter.mpr ⟨hk, hc⟩)), mul_zero]

/-- Linear combination along any algebraic averaging functional. -/
def combine (f : (ι → ℂ) →ₗ[ℂ] ℂ) (d : ι → CDer) : CDer where
  toFun z := f (fun i => d i z)
  map_add' _ _ := by rw [← map_add]; exact congrArg f (funext fun i => map_add (d i) _ _)
  map_smul' q z := by
    rw [RingHom.id_apply, ← map_rat_smul]
    exact congrArg f (funext fun i => map_rat_smul (d i) _ _)
  map_one_eq_zero' := congrArg f (funext fun i => (d i).map_one_eq_zero) |>.trans (map_zero f)
  leibniz' x y := by
    change f (fun i => d i (x * y)) = x • f _ + y • f _
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg f (funext fun i => (d i).leibniz x y)

theorem combine_apply (f : (ι → ℂ) →ₗ[ℂ] ℂ) (d : ι → CDer) (z : ℂ) :
    combine f d z = f (fun i => d i z) := rfl

end CDer

end OAI.NumberTheory.Transcendence
