module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
public import OAI.GroupTheory.Langlands.WeilTransfer

/-!
# Determinant of induction
-/

public section

namespace OAI.NumberTheory.Langlands.LinearMap
open _root_.LinearMap

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
variable [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)

private theorem det_pi_perm_field :
    LinearMap.det (pi fun i => (proj (σ i) : (ι → k) →ₗ[k] k)) = (σ.sign : ℤ) := by
  have h : toMatrix' (pi fun i => (proj (σ i) : (ι → k) →ₗ[k] k)) =
      (1 : Matrix ι ι k).submatrix σ _root_.id := by
    ext i j
    simp [toMatrix'_apply, Pi.single_apply, Matrix.one_apply]
  rw [← det_toMatrix', h, Matrix.det_permute, Matrix.det_one, mul_one]

theorem det_pi_perm :
    LinearMap.det (pi fun i => (proj (σ i) : (ι → M) →ₗ[k] M)) =
      ((σ.sign : ℤ) : k) ^ Module.finrank k M := by
  let e := (Module.finBasis k M).equivFun
  let φ : (ι → M) ≃ₗ[k] (Fin (Module.finrank k M) → ι → k) := {
    toFun x j i := e (x i) j
    invFun y i := e.symm (fun j => y j i)
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp
    left_inv _ := funext fun _ => e.symm_apply_apply _
    right_inv y := funext fun j => funext fun i =>
      congrFun (e.apply_symm_apply (fun j => y j i)) j
  }
  let p : Module.End k (ι → k) := pi fun i => proj (σ i)
  have h : φ.toLinearMap ∘ₗ (pi fun i => proj (σ i)) ∘ₗ φ.symm.toLinearMap =
      pi fun j => p ∘ₗ proj j :=
    LinearMap.ext fun y => funext fun j => funext fun i =>
      congrFun (e.apply_symm_apply (fun j => y j (σ i))) j
  rw [← det_conj _ φ, h, det_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show LinearMap.det p = (σ.sign : ℤ) from det_pi_perm_field σ]

end OAI.NumberTheory.Langlands.LinearMap

namespace OAI.NumberTheory.Langlands.FRep

open GroupTheory.Langlands RepresentationTheory.Langlands

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H] (X : FRep k H)
variable {f : H →* G} [f.range.FiniteIndex] (hf : Function.Injective f)

include hf

section

variable [Fintype (G ⧸ f.range)] [DecidableEq (G ⧸ f.range)]

theorem det_ind_prod (s : CosetSection f) (g : G) :
    (X.ind f).det g =
      ((Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (G ⧸ f.range)) : ℤ) : k) ^ X.dim *
        ∏ i, X.det (s.cocycle g i) := by
  let σ : Equiv.Perm (G ⧸ f.range) := MulAction.toPerm g
  let e := X.indCoordsEquiv hf s
  let D := LinearMap.pi fun i => X.ρ (s.cocycle g i) ∘ₗ LinearMap.proj i
  let P : Module.End k (G ⧸ f.range → X) := LinearMap.pi fun i => LinearMap.proj (σ.symm i)
  have h : e.toLinearMap ∘ₗ (X.ind f).ρ g ∘ₗ e.symm.toLinearMap = P ∘ₗ D :=
    LinearMap.ext fun y => funext fun i => by
      change X.indCoords f s ((X.ind f).ρ g (e.symm y)) i = _
      rw [indCoords_ρ']
      change X.ρ _ (e (e.symm y) _) = _
      rw [e.apply_symm_apply]
      rfl
  change LinearMap.det ((X.ind f).ρ g) = _
  rw [← LinearMap.det_conj _ e, h, LinearMap.det_comp]
  unfold P D
  rw [LinearMap.det_pi_perm, Equiv.Perm.sign_symm, LinearMap.det_pi]
  rfl

theorem det_ind_one (g : G) :
    ((1 : FRep k H).ind f).det g =
      (Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (G ⧸ f.range)) : ℤ) := by
  rw [det_ind_prod _ hf default]
  simp

end

/-- Determinant of induction via the transfer of the determinant. -/
theorem det_ind (g : G) :
    (X.ind f).det g =
      ((1 : FRep k H).ind f).det g ^ X.dim * (ver f X.det.toHomUnits g : k) := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  rw [X.det_ind_prod hf default, det_ind_one hf, ver_eq_prod f _ hf default, Units.coe_prod]
  rfl

end OAI.NumberTheory.Langlands.FRep
