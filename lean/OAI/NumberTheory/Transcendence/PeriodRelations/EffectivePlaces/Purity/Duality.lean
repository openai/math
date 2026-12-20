module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Cohomology
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Reciprocal spectrum under perfect duality
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

variable {V : Type u} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

lemma spec_dualMap (f : Module.End ℂ V) : specCycle f.dualMap = specCycle f := by
  let b := Module.finBasis ℂ V
  rw [specCycle_inj, ← LinearMap.charpoly_toMatrix _ b.dualBasis, LinearMap.dualMap_def,
    LinearMap.toMatrix_transpose, Matrix.charpoly_transpose, LinearMap.charpoly_toMatrix]

lemma coeff_dual (A : SC) (z : ℂ) : (dual A).coeff z⁻¹ = A.coeff z :=
  coeff_mapAtoms (f := invMonoidHom) inv_injective A z

lemma coeff_nozero {f : Module.End ℂ V} (hf : Injective f) :
    (specCycle f).coeff 0 = 0 := by
  have : f.maxGenEigenspace 0 = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨n,e⟩ := (f.mem_maxGenEigenspace ..).mp hx
    rw [zero_smul,sub_zero] at e
    apply hf.iterate n
    simpa only [← Module.End.pow_apply,map_zero] using e
  rw [coeff_specCycle, ← LinearMap.finrank_maxGenEigenspace_eq, this]
  simp

lemma atom_inverse {f g : Module.End ℂ V} (h : g * f = 1) (z : ℂ) :
    (specCycle f).coeff z ≤ (specCycle g).coeff z⁻¹ := by
  by_cases hz : z = 0
  · subst z
    have hf : LeftInverse g f := DFunLike.congr_fun h
    rw [coeff_nozero hf.injective]
    exact specCycle_nonneg _ _
  rw [coeff_specCycle,coeff_specCycle, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  norm_cast
  apply Submodule.finrank_mono
  intro x hx
  obtain ⟨n,e⟩ := (f.mem_maxGenEigenspace ..).mp hx
  refine (g.mem_maxGenEigenspace ..).mpr ⟨n,?_⟩
  have c : Commute g f := h.trans (mul_eq_one_comm.mp h).symm
  have e₁ : g - z⁻¹ • 1 = (-z⁻¹ • g) * (f - z • 1) := by
    rw [smul_mul_assoc, mul_sub, mul_smul_comm, h, mul_one, neg_smul, smul_sub, inv_smul_smul₀ hz]
    exact (neg_sub ..).symm
  rw [e₁, ((c.sub_right ((Commute.one_right _).smul_right _)).smul_left _).mul_pow,
    Module.End.mul_apply, e, map_zero]

lemma spec_inverse {f g : Module.End ℂ V} (h : g * f = 1) :
    dual (specCycle f) = specCycle g := by
  ext z
  obtain ⟨z,rfl⟩ := inv_surjective z
  rw [coeff_dual]
  exact (atom_inverse h z).antisymm (by simpa using atom_inverse (mul_eq_one_comm.mp h) z⁻¹)

lemma spec_perfect {W : Type v} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {f : Module.End ℂ V} {g : Module.End ℂ W}
    (b : V →ₗ[ℂ] Module.Dual ℂ W) (hb : Bijective b) (h : ∀ x y, b (f x) (g y) = b x y) :
    dual (specCycle f) = specCycle g ∧ (specCycle f).coeff 0 = 0 := by
  let e := LinearEquiv.ofBijective b hb
  let k := e.symm.toLinearMap ∘ₗ g.dualMap ∘ₗ b
  have comm (x) : b (k x) = g.dualMap (b x) := e.apply_symm_apply _
  have inv : LeftInverse k f := by
    intro x
    apply hb.1
    rw [comm]
    exact LinearMap.ext (h x)
  refine ⟨?_, coeff_nozero inv.injective⟩
  have ki : (k : Module.End ℂ V) * f = 1 := LinearMap.ext inv
  rw [spec_inverse ki, ← spec_dualMap g]
  exact specCycle_of_bijective hb (LinearMap.ext comm)
