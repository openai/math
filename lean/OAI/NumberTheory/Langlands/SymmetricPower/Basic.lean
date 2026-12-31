module

public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Symmetric power as a functor

Complements the definitions in
`Mathlib.LinearAlgebra.TensorPower.Symmetric`. The universal property
`SymmetricPower.lift`, functoriality for linear maps,
and finiteness.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.SymmetricPower
open _root_.SymmetricPower
open scoped TensorProduct

universe u
variable {R ι : Type u} [CommSemiring R]
variable {M N P : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

theorem ext {f g : Sym[R] ι M →ₗ[R] N} (h : ∀ x, f (tprod R x) = g (tprod R x)) :
    f = g :=
  LinearMap.ext_on (span_tprod_eq_top ..) (by rintro _ ⟨x, rfl⟩; exact h x)

section Lift
variable (f : MultilinearMap R (fun _ : ι => M) N)
  (hf : ∀ (e : Equiv.Perm ι) x, f (x ∘ e) = f x)

include hf in
theorem rel_le_ker :
    addConGen (Rel R ι M) ≤ AddCon.ker (PiTensorProduct.lift f).toAddMonoidHom := by
  rw [AddCon.addConGen_le]
  rintro _ _ ⟨e, x⟩
  change PiTensorProduct.lift f (PiTensorProduct.tprod R x) =
    PiTensorProduct.lift f (PiTensorProduct.tprod R (x ∘ e))
  simpa using (hf e x).symm

/-- Lift a symmetric multilinear map through the symmetric power. -/
def lift : Sym[R] ι M →ₗ[R] N where
  __ := AddCon.lift _ _ (rel_le_ker f hf)
  map_smul' r x := AddCon.induction_on x (fun y => map_smul (PiTensorProduct.lift f) r y)

@[simp]
theorem lift_mk (x) :
    lift f hf (mk R ι M x) = PiTensorProduct.lift f x := rfl

@[simp]
theorem lift_tprod (x : ι → M) : lift f hf (tprod R x) = f x := by
  change PiTensorProduct.lift f (PiTensorProduct.tprod R x) = _
  simp

end Lift

variable (ι) in
/-- Apply a linear map to each tensorand. -/
def map (f : M →ₗ[R] N) : Sym[R] ι M →ₗ[R] Sym[R] ι N :=
  lift ((tprod R).compLinearMap (fun _ => f)) (fun e x => tprod_equiv e (f ∘ x))

@[simp]
theorem map_tprod (f : M →ₗ[R] N) (x : ι → M) :
    map ι f (tprod R x) = ⨂ₛ[R] i, f (x i) := lift_tprod _ _ _

@[simp]
theorem map_id : map ι (.id : M →ₗ[R] M) = .id :=
  ext (fun _ => map_tprod ..)

theorem map_comp (f : N →ₗ[R] P) (g : M →ₗ[R] N) :
    map ι (f.comp g) = (map ι f).comp (map ι g) :=
  ext (fun x => by simp)

theorem map_mk (f : M →ₗ[R] N) :
    (map ι f).comp (mk R ι M) = (mk R ι N).comp (PiTensorProduct.map fun _ => f) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simpa [tprod] using map_tprod f x

variable (ι) in
def congr (e : M ≃ₗ[R] N) : Sym[R] ι M ≃ₗ[R] Sym[R] ι N :=
  LinearEquiv.ofLinearMap (map ι e.toLinearMap) (map ι e.symm.toLinearMap)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp]
theorem congr_apply (e : M ≃ₗ[R] N) (x : Sym[R] ι M) :
    congr ι e x = map ι e.toLinearMap x := rfl

instance (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    [Finite ι] [Module.Finite R M] : Module.Finite R (Sym[R] ι M) :=
  .of_surjective (mk R ι M) (LinearMap.range_eq_top.mp (range_mk ..))

end OAI.NumberTheory.Langlands.SymmetricPower
