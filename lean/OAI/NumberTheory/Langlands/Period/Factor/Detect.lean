module
public import OAI.NumberTheory.Langlands.PeriodFiber
public import OAI.NumberTheory.Langlands.TensorBase
public import OAI.NumberTheory.Langlands.PeriodMatrix

/-!
# Fiber detection for regular actions
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Factor

open scoped TensorProduct
open Function Module Filter Topology

variable {k E K A G L : Type} [Field k] [Field E] [Field K] [CommRing A]
    [Algebra k E] [Algebra k K] [Algebra k A] [Group G]
    [Field L] [Algebra E L]

/-- Orbitwise vanishing after specialization implies zero in a fixed fiber.
The proof eliminates one tensor term at a time. -/
theorem tensor_detect
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [IsAlgClosed E]
    {j : K →ₐ[k] A} {σ : Representation k G A} (r : RegularAction σ j)
    (τ : K →ₐ[k] E)
    (f : E ⊗[k] A →ₐ[E] L)
    (ff : ∀ a, a ≠ 0 → f ((1:E) ⊗ₜ[k] a) ≠ 0)
    (fp : ∀ c, f ((1:E) ⊗ₜ[k] j c) = algebraMap E L (τ c))
    (x : E ⊗[k] A)
    (xf : Algebra.TensorProduct.map (AlgHom.id E E) j (TensorBase.proj τ) * x = x)
    (xe : ∀ g, f (Algebra.TensorProduct.map (AlgHom.id E E)
      (r.toPeriodAction.alg g) x) = 0) : x = 0 := by
  classical
  let ι := Basis.ofVectorSpaceIndex k E
  let b : Basis ι k E := Basis.ofVectorSpace ..
  let t (g) := Algebra.TensorProduct.map (AlgHom.id E E) (r.toPeriodAction.alg g)
  let inc := Algebra.TensorProduct.map (AlgHom.id E E) j
  let e := inc (TensorBase.proj τ)
  have tone (u) : t 1 u = u := by
    induction u with
    | add _ _ h k => rw [map_add,h,k]
    | tmul a b => simp [t]
  have tm (g h u) : t (g*h) u = t g (t h u) := by
    induction u with
    | add _ _ ih k => rw [map_add,ih,k,map_add,map_add]
    | tmul a b => simp [t]
  have ti (g c) : t g (inc c) = inc c := by
    induction c with
    | add _ _ h k => rw [map_add,map_add,h,k]
    | tmul a b => simp [t,inc,r.fixed]
  have fi (c) : f (inc c) = algebraMap E L (TensorBase.evalAlg τ c) := by
    induction c with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | tmul a c =>
      unfold inc
      rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,TensorBase.evalAlg_tmul]
      rw [show a ⊗ₜ[k] j c = a • ((1:E) ⊗ₜ[k] j c) by
            rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        map_smul,fp,Algebra.smul_def,map_mul]
  change e * x = x at xf
  change ∀ g, f (t g x) = 0 at xe
  let c (i : ι) := (TensorBase.coeff (b.coord i) : E ⊗[k] A →ₗ[k] A)
  obtain ⟨s,hx⟩ := (TensorBase.eventually_sum_coeff b x).exists
  change ∑ i ∈ s, b i ⊗ₜ[k] c i x = x at hx
  have coeff_m (i) (a : A) (u) :
      c i (((1:E) ⊗ₜ[k] a) * u) = a * c i u := by
    induction u with
    | add _ _ ih k => rw [mul_add,map_add,ih,k,map_add,mul_add]
    | tmul v w => simp [c]
  have coeff_t (i g u) : c i (t g u) = σ g (c i u) := by
    induction u with
    | add _ _ ih k => rw [map_add,map_add,ih,k,map_add,map_add]
    | tmul v w => simp [c,t]
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using hx.symm
  | @insert i s hi ih =>
    by_cases h : c i x = 0
    · rw [Finset.sum_insert hi,h,TensorProduct.tmul_zero,zero_add] at hx
      exact ih x xf xe hx
    let a := c i x
    let lift := fun a : A => (1:E) ⊗ₜ[k] a
    have rel (g) : lift a * t g x = lift (σ g a) * x := by
      let d := lift a * t g x - lift (σ g a) * x
      have ht : e * t g x = t g x := by
        rw [← show t g e = e from ti .., ← map_mul, xf]
      have hc (j) : c j d = a * σ g (c j x) - σ g a * c j x := by
        unfold d lift
        rw [map_sub, coeff_m, coeff_m, coeff_t]
      apply sub_eq_zero.mp
      apply ih d
      · unfold d
        rw [mul_sub,mul_left_comm,ht,mul_left_comm e,xf]
      · intro g'
        unfold d
        rw [map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,← tm,xe,xe]
        simp
      · have z : c i d = 0 := by rw [hc,mul_comm a,sub_self]
        suffices ∑ j ∈ insert i s, b j ⊗ₜ[k] c j d = d by
          simpa [Finset.sum_insert hi,z] using this
        conv_rhs =>
          unfold d
          rw [← hx,map_sum, Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc]
        simp [TensorProduct.tmul_sub,lift,t]
    have ratio (j') : ∃ c', c j' x = j c' * a := by
      apply r.frac _ _ h
      intro g
      rw [← coeff_t,← coeff_m,← coeff_m]
      exact congrArg (c j') (rel g)
    choose d hd using ratio
    let v := ∑ j ∈ insert i s, b j ⊗ₜ[k] d j
    have hv : inc v * lift a = x := by
      rw [← hx]
      unfold v
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd]
      simp [inc,lift]
    have zero := xe 1
    rw [tone, ← hv, map_mul, fi, mul_eq_zero,
      or_iff_left (ff a h), map_eq_zero] at zero
    rw [← xf, ← hv, ← mul_assoc]
    unfold e
    rw [← map_mul,mul_comm _ v,TensorBase.mul_proj,zero]
    simp

theorem detect
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [IsAlgClosed E]
    {j : K →ₐ[k] A} {σ : Representation k G A} (r : RegularAction σ j)
    (τ : K →ₐ[k] E)
    (f : E ⊗[k] A →ₐ[E] L)
    (ff : ∀ a, a ≠ 0 → f ((1:E) ⊗ₜ[k] a) ≠ 0)
    (fp : ∀ c, f ((1:E) ⊗ₜ[k] j c) = algebraMap E L (τ c))
    (X : FRep E G) {ι : Type} [Fintype ι] (b : Basis ι E X)
    (x : PT k E X A)
    (xp : x ∈ X.periods σ) (xf : x ∈ PT.fiber k E X j τ)
    (xe : ∀ i, f (PT.coords b x i) = 0) : x = 0 := by
  classical
  apply (PT.coords b).injective
  rw [map_zero]; funext i
  apply tensor_detect r τ f ff fp
  · have hx : PT.project j τ x = x := by rw [PT.project_fiber j xf,ite_eq_left rfl]
    have hc := congrArg (PT.coords b) hx
    rw [PT.project_apply,map_smul] at hc
    exact congrFun hc i
  · intro g
    change f ((σ g).baseChange E (PT.coords b x i)) = 0
    have eq : PT.map (X.ρ g⁻¹) LinearMap.id x =
        PT.map LinearMap.id (σ g) x := by
      conv_lhs => rw [← xp g]
      change PT.map _ _ (PT.map _ _ _) = _
      rw [PT.map_map, show (X.ρ g⁻¹).comp (X.ρ g) = LinearMap.id by
        change X.ρ g⁻¹ * X.ρ g = _; rw [← map_mul,inv_mul_cancel,map_one]; rfl]
      rfl
    rw [← PT.coords_map_right,← eq,PT.coords_map_left b]
    simp [Matrix.mulVec,dotProduct,xe]
