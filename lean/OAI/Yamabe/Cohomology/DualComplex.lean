module

public import OAI.Yamabe.Cohomology.CochainComplex
public import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OAI

/-!
# Duality on total cochain complexes
-/

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier.RationalComplex

variable (E : RationalComplex) (D : ℤ)

/-- Dual complex. Dual degrees add up to `D`, an arbitrary fixed integer; no signs. -/
@[expose] public def dual : RationalComplex where
  carrier := Module.Dual ℚ E
  p n := (E.p (D - n)).dualMap
  d := E.d.dualMap
  project_comp m n x := by
    ext y
    change x (E.p (D - n) (E.p (D - m) y)) = _
    rw [E.project_comp]
    by_cases h : m = n
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]; rfl
  d_comp_d x := by
    ext y
    change x (E.d (E.d y)) = _
    rw [E.d_comp_d, map_zero]; rfl
  d_project n x := by
    ext y
    change x (E.p (D - n) (E.d y)) = x (E.d (E.p _ y))
    rw [E.d_project, show D - (n+1) + 1 = D - n by omega]

/-- A functional annihilating cycles is a boundary. -/
public theorem dual_primitive {n : ℤ} (f : Module.Dual ℚ E)
    (hf : (E.dual D).HasDegree n f)
    (h : ∀ x : E, E.HasDegree (D - n) x → E.d x = 0 → f x = 0) :
    ∃ g, (E.dual D).d g = f := by
  change f ∈ LinearMap.range E.d.dualMap
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  intro x hx
  rw [← hf.eq]
  exact h _ (E.hasDegree_p _ x) (by rw [E.d_project, LinearMap.mem_ker.mp hx, map_zero])

/-- A chain annihilated by closed functionals is a boundary. -/
public theorem primitive_of_dual {n : ℤ} (x : E) (hx : E.HasDegree n x)
    (h : ∀ f : Module.Dual ℚ E, (E.dual D).HasDegree (D - n) f → (E.dual D).d f = 0 → f x = 0) :
    ∃ z, E.d z = x := by
  change x ∈ LinearMap.range E.d
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  have hd : (E.dual D).d f = 0 :=
    LinearMap.ext fun y => (Submodule.mem_dualAnnihilator _).mp hf _ ⟨y,rfl⟩
  have : f (E.p (D - (D - n)) x) = 0 :=
    h _ ((E.dual D).hasDegree_p _ f) (by rw [(E.dual D).d_project (D - n) f, hd, map_zero])
  rwa [sub_sub_cancel, hx.eq] at this

public theorem dual_Z {n : ℤ} (h : E.Vanishes (D - n)) :
    (E.dual D).Vanishes n := by
  rw [vanishes_iff]
  intro f hf hd
  rw [cl_zero _ hd]
  refine E.dual_primitive D f hf ?_
  intro x hx hx'
  obtain ⟨z,rfl⟩ := (E.cl_zero hx').mp (h _ (hx.cl hx'))
  exact LinearMap.congr_fun hd z

end Yamabe.Cohomology.AlexanderSpanier.RationalComplex

end

end OAI
