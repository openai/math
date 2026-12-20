module

public import OAI.NumberTheory.ShaAV.Smooth.Dimension

/-!
# Parameter arc velocities

The affine velocities of an arc solving for the parameters map to the standard
basis by the parameter matrix. They are a tangent basis. In particular existence
of such an arc already implies regularity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

open MvPowerSeries
namespace PV.Inf

variable {X : PV} {σ : Type*} (ξ : X.Arc σ)

/-- Arc velocities in affine coordinates. -/
def velocityAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  coeff (Finsupp.single j 1) (ξ.aff i k)

lemma velocityAff_lead : ξ.velocityAff (X.lead ξ.base) = ξ.velocity := by
  funext j k
  simp [velocityAff, velocity]

lemma velocityAff_eq (i : X.ι) :
    ξ.velocityAff i = (ξ.map MultiDual.trunc).dirsAff i := by
  funext j k
  rw [dirsAff, map_aff]
  rfl

lemma velocityAff_mem_tangent {i : X.ι} (hi : X.coord ξ.base i ≠ 0) (j : σ) :
    ξ.velocityAff i j ∈ X.tangent ξ.base i := by
  rw [velocityAff_eq]
  exact (ξ.map MultiDual.trunc).dirsAff_mem_tangent hi j

lemma linearIndependent_velocity_iff [Fintype σ] {i : X.ι} (hi : X.coord ξ.base i ≠ 0) :
    LinearIndependent ℂ ξ.velocity ↔ LinearIndependent ℂ (ξ.velocityAff i) := by
  rw [velocityAff_eq, ← dirs_map_trunc]
  exact (ξ.map MultiDual.trunc).linearIndependent_dirs_iff hi

end PV.Inf
namespace AV
namespace Params

variable {X : AV} (p : X.Params)

lemma lin_velocityAff {σ : Type*} (ξ : X.Arc σ) (j : σ) (a : Fin X.g) :
    p.lin (ξ.velocityAff X.den j) a = coeff (Finsupp.single j 1) (p.evalInf ξ a) := by
  simp [lin_apply, PV.Inf.velocityAff, evalInf, MvPowerSeries.algebraMap_apply]

lemma lin_velocity {σ : Type*} (ξ : X.Arc σ) (hξ : ξ.base = 0) (j : σ) (a : Fin X.g) :
    p.lin (ξ.velocity j) a = coeff (Finsupp.single j 1) (p.evalInf ξ a) := by
  rw [← ξ.velocityAff_lead, hξ]
  exact p.lin_velocityAff ξ j a

variable {p} {x : X} {ξ : X.Arc (Fin X.g)}

lemma IsArc.lin_velocityAff (h : p.IsArc x ξ) (j : Fin X.g) :
    p.lin (ξ.velocityAff X.den j) = Pi.single j 1 := by
  funext a
  rw [Params.lin_velocityAff, h.2]
  have e : (Finsupp.single j 1 : Fin X.g →₀ ℕ) = Finsupp.single a 1 ↔ a = j := by
    constructor
    · intro he
      by_contra hne
      simpa [hne] using DFunLike.congr_fun he j
    · rintro rfl; rfl
  simp [coeff_X, coeff_C, Pi.single_apply, e]

lemma IsArc.linearIndependent_velocity (h : p.IsArc x ξ) (hx : X.coord x X.den ≠ 0) :
    LinearIndependent ℂ ξ.velocity := by
  rw [ξ.linearIndependent_velocity_iff (i := X.den) (by rwa [h.1])]
  apply LinearIndependent.of_comp p.lin
  convert (Pi.basisFun ℂ (Fin X.g)).linearIndependent using 1
  funext j
  simp [h.lin_velocityAff]

lemma IsArc.reg (h : p.IsArc x ξ) (hx : X.coord x X.den ≠ 0) : p.Reg x := by
  rw [p.reg_iff_exists hx (X.tangent_dimension hx)]
  intro z
  refine ⟨∑ j, z j • ξ.velocityAff X.den j, ?_, ?_⟩
  · rw [← h.1]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (ξ.velocityAff_mem_tangent (by rwa [h.1]) _)
  · funext a
    simp [h.lin_velocityAff, Finset.sum_apply, Pi.single_apply]

variable (p) [SmoothKit]

lemma isArc_arc (hx : p.Reg x) : p.IsArc x (p.arc x) :=
  ⟨p.arc_base x, p.evalInf_arc hx⟩

lemma linearIndependent_velocity_arc (hx : p.Reg x) :
    LinearIndependent ℂ (p.arc x).velocity :=
  (p.isArc_arc hx).linearIndependent_velocity hx.1

lemma linearIndependent_velocity_translate_arc (x z : X) (hx : p.Reg x) :
    LinearIndependent ℂ (X.lift z + p.arc x).velocity :=
  ((p.arc x).linearIndependent_velocity_translate z).mpr (p.linearIndependent_velocity_arc hx)

lemma linearIndependent_velocity_translate (x : X) :
    LinearIndependent ℂ (X.lift x + p.arc 0).velocity :=
  p.linearIndependent_velocity_translate_arc 0 x p.reg_zero

end Params

theorem exists_regular_arc [SmoothKit] (X : AV) (x : X) :
    ∃ ξ : X.Arc (Fin X.g), ξ.base = x ∧ LinearIndependent ℂ ξ.velocity := by
  obtain ⟨p⟩ := X.params_nonempty
  exact ⟨_, by simp, p.linearIndependent_velocity_translate x⟩

end AV
end SAV
