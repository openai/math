module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Weight
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Support of joint weights through tensor generation
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module FRep
variable {k G I J : Type} [Field k] [Group G] {X Y : FRep k G}
  {a : I → G} {χ : I → k} {P : (I → k) → Prop}

namespace Supports

theorem prod (x : Supports X a P) (y : Supports Y a P) : Supports (X.prod Y) a P := by
  obtain ⟨J,b,w,h,p⟩ := x
  obtain ⟨L,c,u,k,q⟩ := y
  refine ⟨_,b.prod c, Sum.elim w u, ?_, fun j => by cases j <;> [apply p; apply q]⟩
  intro s i
  change ((X.ρ (a i)).prodMap (Y.ρ (a i))) ((b.prod c) s) =
    Sum.elim w u s i • (b.prod c) s
  cases s <;> apply Prod.ext <;> simp [Basis.prod_apply, h _ _, k _ _]

theorem tensor (x : Supports X a P) (y : Supports Y a P)
    (m : ∀ χ ψ, P χ → P ψ → P (χ * ψ)) : Supports (X.tensor Y) a P := by
  obtain ⟨J,b,w,h,p⟩ := x
  obtain ⟨L,c,u,k,q⟩ := y
  refine ⟨_,b.tensorProduct c, fun i => w i.1 * u i.2, ?_,
    fun _ => m _ _ (p _) (q _)⟩
  rintro ⟨j,l⟩ i
  rw [ρ_tensor, Basis.tensorProduct_apply, TensorProduct.map_tmul, h, k,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rfl

theorem dual (x : Supports X a P) (inv : ∀ χ, P χ → P χ⁻¹) : Supports X.dual a P := by
  classical
  obtain ⟨J,b,w,h,p⟩ := x
  have := Module.Finite.finite_basis b
  refine ⟨_, b.dualBasis, fun j => (w j)⁻¹, ?_, fun j => inv _ (p j)⟩
  intro j i
  have hn : w j i ≠ 0 := by
    intro hz
    have e := X.ρ.inv_self_apply (a i) (b j)
    rw [h,hz,zero_smul,map_zero] at e
    exact b.ne_zero _ e.symm
  rw [ρ_dual]
  refine LinearMap.ext fun v => ?_
  change (b.dualBasis j) (X.ρ (a i)⁻¹ v) = (w j i)⁻¹ * (b.dualBasis j) v
  rw [Basis.dualBasis_apply, Basis.dualBasis_apply, eq_inv_mul_iff_mul_eq₀ hn]
  have t := h.coord (X.ρ (a i)⁻¹ v) i j
  rw [Representation.self_inv_apply] at t
  exact t.symm

theorem surj (x : Supports X a P) (f : X.Hom Y) (hf : Function.Surjective f) :
    Supports Y a P := by
  obtain ⟨J,b,w,h,p⟩ := x
  apply supports_of_span
  let S := Submodule.span k {v : Y | ∃ χ, P χ ∧ ∀ i, Y.ρ (a i) v = χ i • v}
  have u : ⊤ ≤ S.comap f.toLinearMap := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    change f (b j) ∈ S
    refine Submodule.subset_span ⟨_,p j,fun i => ?_⟩
    rw [← Representation.IntertwiningMap.isIntertwining, h, map_smul]
  intro y _
  obtain ⟨v,rfl⟩ := hf y
  exact u (Submodule.mem_top (x := v))

theorem generated (x : Supports X a P) (gen : X.TensorGenerated Y)
    (one : P 1) (mul : ∀ χ ψ, P χ → P ψ → P (χ * ψ)) (inv : ∀ χ, P χ → P χ⁻¹) :
    Supports Y a P := by
  induction gen with
  | self => exact x
  | one =>
    apply supports_of_span
    intro v _
    refine Submodule.subset_span ⟨_,one,fun i => ?_⟩
    exact (one_smul k v).symm
  | prod _ _ i j => exact i.prod j
  | tensor _ _ i j => exact i.tensor j mul
  | dual _ i => exact i.dual inv
  | @sub U V _ e i =>
    obtain ⟨f, hf⟩ := e
    have u : Supports U.dual a P := (i.dual inv).surj f.dualMap
      (LinearMap.dualMap_surjective_of_injective (f := f.toLinearMap) hf)
    exact (u.dual inv).surj U.bidual.symm.toIntertwiningMap
      U.bidual.symm.toLinearEquiv.surjective

end Supports
