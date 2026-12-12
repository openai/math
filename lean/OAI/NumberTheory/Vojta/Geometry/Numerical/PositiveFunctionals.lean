module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.PseudoeffectiveCone

/-!
# Testing pseudo-effectivity by additive functionals
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

private theorem relation
    {G ι σ : Type*} [AddCommGroup G]
    (f : ι → (G →+ ℝ)) (ints : ∀ i g, ∃ z : ℤ, (z : ℝ) = f i g)
    (d : G →+ ℝ) (ker : ∀ g, (∀ i, f i g = 0) → d g = 0)
    (c : σ → ℝ) (s : Finset σ) (x : σ → G)
    (h : ∀ i, ∑ a ∈ s, c a • f i (x a) = 0) :
    ∑ a ∈ s, c a • d (x a) = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert b s hb ih =>
    by_cases hz : ∀ i, f i (x b) = 0
    · rw [Finset.sum_insert hb, ker _ hz, smul_zero, zero_add]
      exact ih x fun i => by simpa [Finset.sum_insert hb, hz] using h i
    obtain ⟨i, hi⟩ := not_forall.mp hz
    choose z he using fun a => ints i (x a)
    let y (a : σ) := z b • x a - z a • x b
    have hy (g : G →+ ℝ) :
        ∑ a ∈ s, c a • g (y a) =
          f i (x b) * ∑ a ∈ insert b s, c a • g (x a) := by
      calc
        _ = ∑ a ∈ insert b s, c a • g (y a) := by
          rw [Finset.sum_insert hb, show y b = 0 from sub_self _, map_zero, smul_zero, zero_add]
        _ = ∑ a ∈ insert b s, (f i (x b) * (c a • g (x a))
            - (c a • f i (x a)) * g (x b)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp only [y, map_sub, map_zsmul, zsmul_eq_mul, he, smul_eq_mul]
          ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero,
          ← Finset.mul_sum]
    have eq := ih y fun j => by rw [hy, h, mul_zero]
    rw [hy] at eq
    exact (mul_eq_zero.mp eq).resolve_left hi

open Additive

variable {X : Scheme.{0}}

/-- Any additive functional killing the numerical kernel gives a real linear form
on numerical space (integer-valued test coordinates). -/
lemma extends_linear (additive : ∀ L M : X.Line, degrees (L*M) = degrees L + degrees M)
    (d : Additive X.Line →+ ℝ)
    (ker : ∀ L, degrees L = 0 → d (ofMul L) = 0) :
    ∃ F : NOne X →ₗ[ℝ] ℝ, ∀ L, F (numClass L) = d (ofMul L) := by
  let p := Finsupp.linearCombination ℝ (numClass (X := X))
  let q := Finsupp.linearCombination ℝ (fun L => d (ofMul L))
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.map_injective_of_injective (NOne X).subtype_injective
    rw [Finsupp.range_linearCombination, Submodule.map_subtype_top,
      Submodule.map_span, ← Set.range_comp]
    rfl
  let f (t : Test X) : Additive X.Line →+ ℝ :=
    AddMonoidHom.mk' (fun L => degrees L.toMul t) (fun L M => congrFun (additive _ _) t)
  have h : LinearMap.ker p ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hx ⊢
    refine relation f (fun _ _ => ⟨_, rfl⟩) d
      (fun _ hg => ker _ (funext hg)) x x.support ofMul ?_
    intro i
    let ev := (LinearMap.proj i).comp (NOne X).subtype
    have eq := congrArg ev hx
    simp only [map_sum, map_smul, map_zero] at eq
    exact eq
  refine ⟨((LinearMap.ker p).liftQ q h).comp
    (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun L => ?_⟩
  rw [show numClass L = p (Finsupp.single L 1) by simp [p], LinearMap.comp_apply,
    LinearEquiv.coe_coe, p.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  simp [q]

/-- A linear form nonnegative on effective divisors is nonnegative on
pseudo-effective classes. -/
lemma nonneg_of_pseudoeffective {F : NOne X →ₗ[ℝ] ℝ}
    (nn : ∀ L, Eff L → 0 ≤ F (numClass L))
    {z} (hz : z ∈ pseudoeffective X) : 0 ≤ F z := by
  let : TopologicalSpace (NOne X) := numericalTopology _
  have hF : Continuous F :=
    (continuous_apply F).comp (continuous_induced_dom
      (f := fun x : NOne X => fun g : NOne X →ₗ[ℝ] ℝ => g x))
  refine (isClosed_le continuous_const hF).closure_subset ?_
  refine closure_mono ?_ hz
  intro y hy
  change 0 ≤ F y
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨_, h, rfl⟩ := hx; exact nn _ h
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | smul c x _ hx =>
    change 0 ≤ F ((c : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg c.prop hx

/-- An effective representative (up to nonnegative scaling) belongs to
the pseudo-effective cone. -/
lemma mem_of_eff_smul (L : X.Line) (h : Eff L) (r : ℝ) (hr : 0 ≤ r) :
    r • numClass L ∈ pseudoeffective X := by
  let : TopologicalSpace (NOne X) := numericalTopology _
  exact subset_closure ((effCone X).smul_mem hr
    (Submodule.subset_span ⟨_, h, rfl⟩))

end OAI.NumberTheory.Vojta.Geometry.Numerical
