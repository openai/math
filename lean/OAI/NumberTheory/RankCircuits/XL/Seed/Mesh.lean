module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Stamp
public import OAI.NumberTheory.RankCircuits.Place

import OAI.NumberTheory.RankCircuits.Analytic.Box

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Module Filter Topology

/-! Normal coordinates. -/

private lemma rationalizers :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x, Tendsto (fun n ↦ (f n x : ℝ)) atTop (𝓝 x) := by
  let b := Free.chooseBasis ℚ ℝ
  choose u hu using (show ∀ i, ∃ u : ℕ → ℚ, Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (b i)) from
    fun i ↦ by
      obtain ⟨u,m,t⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (b i))
      choose v hv using m
      exact ⟨v, by simpa [hv]⟩)
  refine ⟨fun n ↦ b.constr ℚ (fun i ↦ u i n), ?_⟩
  intro x
  have h : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    simp_rw [Basis.constr_basis]
    exact hu i
  | zero => simp
  | add _ _ _ _ hx hy =>
    simp_rw [map_add,Rat.cast_add]; exact hx.add hy
  | smul r _ _ hx =>
    simp_rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_const_nhds.mul hx

variable {K : Type} [Field K] [NumberField K]

def rails : Move (Deck K) (Arch K) where
  act g σ := σ.comp (g⁻¹.toAlgHom.toRingHom)
  one _ := RingHom.ext fun _ ↦ rfl
  mul _ _ _ := RingHom.ext fun _ ↦ rfl

lemma rails_apply (g : Deck K) (σ : Arch K) (x : K) :
    rails g σ x = σ (g⁻¹ x) := rfl

lemma rails_free (Q : Subgroup (Deck K)) (σ : Arch K) : rails.Free Q σ := by
  intro g _ h
  ext x
  apply σ.injective
  simpa [rails_apply] using (DFunLike.congr_fun h (g x)).symm

lemma mesh_exists : ∃ f : K ≃ₗ[ℚ] (Arch K → ℚ), ∀ g : Deck K, ∀ x : K, ∀ σ,
    f (g x) σ = f x (rails g⁻¹ σ) := by
  let b := (integralBasis K).reindex (HR.archIdx (integralBasis K))
  obtain ⟨u,t⟩ := rationalizers
  let A (n : ℕ) := Matrix.of fun σ i ↦ (u n (hart σ (b i)) : ℝ)
  let B := Matrix.of fun σ i ↦ hart σ (b i)
  have lim : Tendsto A atTop (𝓝 B) :=
    tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun i ↦ t _
  have ne : B.det ≠ 0 := by
    intro h
    have e := HR.hart_det b
    change |B.det| ^ 2 = _ at e
    simp [h] at e
    exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using e.symm)
  obtain ⟨n,hn⟩ := (lim.eventually
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ne)).exists
  have inj : Function.Injective (A n).mulVec := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  let f : K →ₗ[ℚ] (Arch K → ℚ) := LinearMap.pi fun σ ↦
    (u n).comp ({ hart σ with map_smul' := map_rat_smul (hart σ) } : K →ₗ[ℚ] ℝ)
  have eq (x : K) : (A n).mulVec (fun i ↦ (b.repr x i : ℝ)) = fun σ ↦ (f x σ : ℝ) := by
    funext σ
    calc
      _ = ↑(f (∑ i, b.repr x i • b i) σ) := by
        simp_rw [map_sum,Finset.sum_apply,map_smul, Pi.smul_apply,smul_eq_mul,
          Rat.cast_sum,Rat.cast_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm (f (b i) σ : ℝ) _
      _ = _ := by rw [Basis.sum_repr]
  have hi : Function.Injective f := fun x y e ↦ b.repr.injective
    (Finsupp.ext fun i ↦ Rat.cast_injective (congrFun
      (inj ((eq x).trans (by rw [eq y,e]))) i))
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq f hi
    (by rw [finrank_fintype_fun_eq_card]; exact finrank_eq_card_basis b), fun g x σ ↦ ?_⟩
  change u n (hart σ (g x)) = u n (hart (rails g⁻¹ σ) x)
  simp [hart, rails_apply]

def mesh : K ≃ₗ[ℚ] (Arch K → ℚ) := mesh_exists.choose

lemma mesh_deck (g : Deck K) (x : K) (σ : Arch K) :
    mesh (g x) σ = mesh x (rails g⁻¹ σ) := mesh_exists.choose_spec ..

def railBasis : Basis (Arch K) ℚ K := Basis.ofEquivFun mesh

lemma mesh_repr (x : K) (σ : Arch K) : railBasis.repr x σ = mesh x σ := rfl

lemma mesh_sum (x : K) : ∑ σ, mesh x σ • railBasis σ = x :=
  railBasis.sum_repr x

lemma mesh_trace (x : K) (σ : Arch K) :
    mesh x σ = Algebra.trace ℚ K (x * railBasis.traceDual σ) := by
  rw [← mesh_repr, ← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply]
  simp
